import NormANN.Source.Proof.Bootstrap

namespace NormANN.Source.Adapter
open WordRam RamLang RamLang.Compiler Port Sizing

def finishCode : Code := [.mov 0 (.reg ABI.result),.halt]

def adapter (source : Port.Program) (build : Bool) (space : Nat) :=
  prepare source build ++ (invoke source source.table.entry stackOffset space ++ finishCode)

/-- The header contains the redirection slot and the common error handler.
    No unreachable copy of the ordinary invocation wrapper is emitted. -/
def core (source : Port.Program) := source.linkAt (.halt :: errorCode) 3 1

def image (source : Port.Program) (build : Bool) (space : Nat) : NormANN.Program :=
  ⟨withEntry (core source).code (adapter source build space),(core source).ports⟩

variable {source : Port.Program} {build : Bool} {space : Nat} {s : Shape}

theorem core_linked : Linked source 3 1 (core source) := by
  have h := CodeAt.toArray ((Instr.halt :: errorCode) ++ source.code 3 1)
  exact ⟨h.suffix,rfl,h.prefix.tail,by decide⟩

theorem linked : Linked source 3 1 (image source build space) :=
  ⟨core_linked.atBody.withEntry (by decide) _,rfl,core_linked.failure.withEntry (by decide) _,by decide⟩

theorem core_mark : source.mark 3 < (core source).code.size := by
  have h := (core_linked (source := source)).marked
  rw [isPort,Bool.and_eq_true,beq_iff_eq] at h
  exact (Array.getElem?_eq_some_iff.mp h.2).1

theorem adapter_at :
    CodeAt (image source build space).code (core source).code.size (adapter source build space) :=
  withEntry_adapter _ _

theorem redirect {m : DataMemory s.w} {e : Port.Env s.d s.w} :
    let start := s.start (protect s build) m
    Walk (image source build space) e (protect s build) (limits s build)
      start {start with pc := (core source).code.size} 1 := by
  intro start
  apply Walk.single (event := none) _ trivial
  unfold WordRam.Step WordRam.step
  have hp : 0 < (core source).code.size := Nat.zero_lt_of_lt core_mark
  rw [show start.pc = 0 from rfl, image]
  simp only [withEntry_zero _ _ hp]

theorem finish {t : Machine w} {e : Port.Env d w} {k : Nat} {l : Limits}
    (hc : CodeAt (image source build space).code t.pc finishCode)
    (hi : (core source).code.size ≤ t.pc) :
    Exec (image source build space) e.oracle e.ρ e.bits k l t
      (t.put 0 (t.regs ABI.result)) 2 0 := by
  let u := t.put 0 (t.regs ABI.result)
  have hu : isPort (image source build space) u.pc = false := by
    have ne : u.pc ≠ source.mark 3 := by
      have h := core_mark (source := source)
      change t.pc+1 ≠ _
      omega
    simp [isPort,linked.ports,ne]
  have step : WordRam.Step (image source build space).code e.ρ t u none := by
    unfold WordRam.Step WordRam.step
    rw [hc.head]
    rfl
  apply Walk.single (e := e) (k := k) (l := l) step trivial (i := 1) (c := 0)
  apply Exec.halt
  rw [tick,ite_eq_right (by simp [hu]),WordRam.step,show u.pc = t.pc+1 from rfl,hc.tail.head]

def overhead (s : Shape) (build : Bool) := 1 + startup s build + 15 + 2

/-- The public six-register interface. The caller supplies only the source
    entry contract, a checked layout, and a numerical budget. All dirty stack
    frames and the public halt are covered by the resulting execution. -/
theorem machine {f : RamLang.Function} {work peak : Nat} {post : Post s.d s.w}
    (lib : Library source) (hs : s.Room) (oracle : Tuple s.d → ℤ) (ρ : RandomMemory s.w)
    (b : Nat) (m : DataMemory s.w)
    (fit : source.FitsAt 3 (image source build space) s.w)
    (entry : source.table.functions[source.table.entry]? = some f)
    (regular : source.table.entry ≠ source.id) (arity : f.parameters.length = 1)
    (room : f.frameSize+peak ≤ space) (bound : space ≤ 65536)
    (time : overhead s build + work ≤ (limits s build).steps)
    (body : ∀ mem, Prepared s build mem → (∀ a, a.toNat < live s build → mem a = m a) →
      Contract source (env s build space hs oracle ρ b) (space-f.frameSize) f.body
        (some (word s.w (context s build)) :: List.replicate f.locals.length none) mem post work peak)
    (ok : ∀ flow out xs, post flow out xs → (∃ v, flow = .returned v) ∧
      Safe (env s build space hs oracle ρ b) (protect s build) (limits s build) xs) :
    ∃ t out xs, Runs (image source build space) oracle ρ b (protect s build) (limits s build)
        (s.start (protect s build) m) t ∧
      post (.returned (t.regs 0)) out xs ∧
      ApplicationMemory (stack s build space) out t.mem := by
  let e := env s build space hs oracle ρ b
  let start := s.start (protect s build) m
  let r := {start with pc := (core source).code.size}
  have code : CodeAt (image source build space).code r.pc (adapter source build space) := adapter_at
  have reserve := reservation s build space hs oracle ρ b bound
  have high : context s build+14 ≤ (limits s build).words := by
    rw [words]
    have h := capacity s build space bound
    simp only [stack,stackOffset] at h
    omega
  obtain ⟨u,i,prep,hprep,upc,ptr,ready,preserve⟩ :=
    prepare_steps (r := r) (e := e) lib hs linked fit code.prefix rfl reserve.words high
  have code' : CodeAt (image source build space).code u.pc
      (invoke source source.table.entry stackOffset space ++ finishCode) := by
    rw [upc]; exact code.suffix
  have ret : u.pc+13 < modulus s.w := code'.suffix.address_fits fit.1
  obtain ⟨v,n,out,xs,call,hn,calls,vpc,_,hp,app⟩ := launch linked fit code'.prefix ret ptr reserve
    entry regular arity (by omega) (body _ ready preserve) ok
  have endCode : CodeAt (image source build space).code v.pc finishCode := by
    rw [vpc]; exact code'.suffix
  have hi : (core source).code.size ≤ v.pc := by
    change u.pc = (core source).code.size+_ at upc
    omega
  have endRun := finish (e := e) (l := limits s build) (k := protect s build) endCode hi
  have jump := redirect (source := source) (space := space) (s := s) (build := build) (m := m) (e := e)
  have run := jump (prep (call endRun))
  refine ⟨_,out,xs,⟨_,_,run,?_,?_⟩,hp,app⟩
  · unfold overhead at time
    omega
  · have eq : (limits s build).calls = (limits s build).steps := by cases build <;> rfl
    rw [eq]
    unfold overhead at time
    omega

end NormANN.Source.Adapter
