import NormANN.Source.Compiler.PortLink
import RamLang.Compiler.Proofs.Simulation
import NormANN.Source.Compiler.PortContract

namespace NormANN.Source.Port
open WordRam RamLang RamLang.Compiler RamLang.ABI

/-- During the two moves after a request only r10 represents the stack.
    The exception permits neither ordinary memory traffic nor calls. -/
def Bounded (image : NormANN.Program) (top : Nat) (s : Machine w)
    (event : Option (Access w)) : Prop :=
  (s.regs sp).toNat ≤ top ∨ (s.regs savedSP).toNat ≤ top ∧ event = none ∧
    (image.code[s.pc]? = some (.mov result (.reg sp)) ∨
     image.code[s.pc]? = some (.mov sp (.reg savedSP)))

/-- Instruction-by-instruction certificate. The two traces retain physical
    accesses (including frames) and ordered source observations respectively. -/
inductive Path (image : NormANN.Program) (e : Env d w) (top : Nat) :
    Bool → Nat → Machine w → Machine w → List (Access w) → Log d w → Prop
  | done (bound : (s.regs sp).toNat ≤ top) : Path image e top false 0 s s [] []
  | halt (bound : (s.regs sp).toNat ≤ top) (stop : tick image e.oracle e.ρ s = .halt) :
      Path image e top true 1 s s [] []
  | next (step : WordRam.Step image.code e.ρ s t a) (bound : Bounded image top s a)
      (tail : Path image e top endFlag n t u trace xs) :
      Path image e top endFlag (n+1) s u (a.toList ++ trace)
        (ordinary d (projectTrace e.stack a.toList) ++ xs)
  | norm (marked : isPort image s.pc) (valid : PortOK e.bits e.oracle s e.words)
      (bound : (s.regs savedSP).toNat ≤ top)
      (tail : Path image e top endFlag n
        (s.put sp (BitVec.ofInt w (e.oracle (buffer s d)))) u trace xs) :
      Path image e top endFlag (n+1) s u trace
        (.norm ⟨s.regs sp,buffer s d,e.oracle (buffer s d)⟩ :: xs)

namespace Path
variable {p : NormANN.Program} {e : Env d w} {top top' n m base : Nat} {b : Bool}
    {s t u : Machine w} {trace log : List (Access w)} {xs ys : Log d w}

theorem mono (h : Path p e top b n s t trace xs) (ht : top ≤ top') :
    Path p e top' b n s t trace xs := by
  induction h with
  | done bound => exact .done (bound.trans ht)
  | halt bound stop => exact .halt (bound.trans ht) stop
  | next step bound _ ih =>
    refine .next step ?_ ih
    exact bound.imp (·.trans ht) fun h => ⟨h.1.trans ht,h.2⟩
  | norm marked valid bound _ ih => exact .norm marked valid (bound.trans ht) ih

theorem trans (h : Path p e top false n s t trace xs) (k : Path p e top b m t u log ys) :
    Path p e top b (n+m) s u (trace++log) (xs++ys) := by
  generalize hb : false = flag at h
  induction h with
  | done => simpa using! k
  | halt => contradiction
  | next step bound _ ih =>
    simpa only [Nat.succ_add,List.append_assoc] using! Path.next step bound (ih k hb)
  | norm marked valid bound _ ih =>
    simpa only [Nat.succ_add,List.cons_append] using! Path.norm marked valid bound (ih k hb)

theorem finish (h : Path p e top b n s t trace xs) : (t.regs sp).toNat ≤ top := by
  induction h with
  | done bound | halt bound _ => exact bound
  | next _ _ _ ih | norm _ _ _ _ ih => exact ih

theorem plain (hs : WordRam.Steps p.code e.ρ n s t trace)
    (hb : StackBound p.code e.ρ s n top) :
    Path p e top false n s t trace (ordinary d (projectTrace e.stack trace)) := by
  induction hs with
  | refl => exact .done (hb 0 le_rfl)
  | @cons s t a n u log step tail ih =>
    have ht : StackBound p.code e.ρ t n top := by
      intro k hk
      have h := hb (k+1) (by omega)
      unfold WordRam.Step at step
      simpa only [WordRam.run,step,WordRam.RunResult.prepend] using! h
    simpa only [project_append,ordinary,List.map_append] using!
      Path.next step (Or.inl (hb 0 (Nat.zero_le _))) (ih ht)

theorem silent (hs : WordRam.Steps p.code e.ρ n s t trace)
    (hb : StackBound p.code e.ρ s n top) (hp : projectTrace e.stack trace = []) :
    Path p e top false n s t trace [] := by
  simpa only [hp,ordinary,List.map_nil] using! plain (p := p) (e := e) hs hb

theorem terminal (hs : WordRam.TerminatesIn p.code e.ρ s n t [])
    (hb : StackBound p.code e.ρ s n top) (hu : isPort p t.pc = false) :
    Path p e top true n s t [] [] := by
  obtain ⟨n,rfl,steps,stop⟩ := hs
  have h := silent (p := p) (e := e) steps (top := top) (fun k hk => hb k (by omega)) rfl
  exact h.trans (.halt h.finish (by simp [tick,hu,stop]))

theorem preserves (h : Path p e top b n s t trace xs)
    (hp : (framePolicy e.stack base top).AllowsTrace trace)
    (ha : e.stack.Contains a) (hl : a.toNat < base) : t.mem a = s.mem a := by
  induction h with
  | done | halt => rfl
  | next step _ _ ih =>
    obtain ⟨h₁,h₂⟩ := (AccessPolicy.allowsTrace_append _).mp hp
    exact (ih h₂).trans (below_frame_preserved (.cons step (.refl _))
      (by simpa only [List.append_nil] using! h₁) ha hl)
  | norm _ _ _ _ ih => exact ih hp

theorem projection (h : Path p e top b n s t trace xs) :
    projectTrace e.stack trace = accesses xs := by
  induction h with
  | done | halt => rfl
  | next _ _ _ ih => rw [project_append,accesses_append,accesses_ordinary,ih]
  | norm _ _ _ _ ih => exact ih

theorem calls (h : Path p e top b n s t trace xs) : (requests xs).length ≤ n := by
  induction h with
  | done | halt => exact Nat.zero_le _
  | next _ _ _ ih => simp only [requests_append,requests_ordinary,List.nil_append]; omega
  | norm _ _ _ _ ih => exact Nat.succ_le_succ ih

theorem unmarked {a : Option (Access w)} (h : WordRam.Step p.code e.ρ s t a) :
    isPort p s.pc = false := by
  by_cases he : p.code[s.pc]? = some .halt
  · simp [WordRam.Step,WordRam.step,he] at h
  · simp [isPort,he]

variable {l : Limits} {k : Nat}

/-- A continuing certificate prepends its exact time and request count
    to an arbitrary continuation, even one using another stack region. -/
theorem run (h : Path p e top b n s t trace xs)
    (hw : e.words = l.words) (lo : k ≤ e.stack.base) (hi : e.stack.base + e.stack.size ≤ e.words)
    (safe : ∀ a ∈ accesses xs, Permitted l k (some a)) {c : Nat}
    (rest : if b then t = u ∧ m = 0 ∧ c = 0 else Exec p e.oracle e.ρ e.bits k l t u m c) :
    Exec p e.oracle e.ρ e.bits k l s u (m+n) (c+(requests xs).length) := by
  induction h with
  | done => exact rest
  | halt _ stop =>
    obtain ⟨rfl,rfl,rfl⟩ := (ite_eq_left rfl).mp rest
    exact .halt stop
  | @next s t a flag n u log xs step bound tail ih =>
    rw [accesses_append,accesses_ordinary,List.forall_mem_append] at safe
    have hu := unmarked (p := p) (e := e) step
    have hm : Permitted l k a := by
      cases a with
      | none => trivial
      | some event =>
        by_cases ha : applicationEvent e.stack event = true
        · exact safe.1 _ (by simp [projectTrace,ha])
        · cases event <;> simp [applicationEvent] at ha
          all_goals simp only [Permitted]; omega
    have ht : tick p e.oracle e.ρ s = .next t a := by rw [tick,ite_eq_right (by simp [hu])]; exact step
    simpa only [requests_append,requests_ordinary,List.nil_append,hu,Bool.false_eq_true,
      ite_false,Nat.add_zero,Nat.add_succ] using Exec.next ht hm (by simp [hu]) (ih safe.2 rest)
  | norm marked valid _ _ ih =>
    have ht := Exec.next (p := p) (oracle := e.oracle) (ρ := e.ρ)
      (event := none) (s := _) (by rw [tick,ite_eq_left marked]; rfl) (by trivial)
      (fun _ => hw ▸ valid) (ih safe rest)
    simpa only [marked,ite_true,requests,List.filterMap_cons,List.length_cons,Nat.add_succ] using! ht

/-- A halted certificate is an exact execution. Both stack and application
    traffic are checked, including stores to previously dirty frames. -/
theorem exec (h : Path p e top true n s t trace xs)
    (hw : e.words = l.words) (lo : k ≤ e.stack.base) (hi : e.stack.base + e.stack.size ≤ e.words)
    (safe : ∀ a ∈ accesses xs, Permitted l k (some a)) :
    Exec p e.oracle e.ρ e.bits k l s t n (requests xs).length := by
  simpa only [Nat.zero_add] using! h.run hw lo hi safe
    (u := t) (m := 0) (c := 0) (by simp)

end Path
end NormANN.Source.Port
