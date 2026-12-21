import NormANN.Source.Compiler.EntryAt

namespace NormANN.Source.Adapter
open WordRam RamLang RamLang.Compiler RamLang.ABI Port

/-- Exact execution prefixes outside and between invocations. The stack
    region can change when an invocation has returned. -/
def Walk (p : NormANN.Program) (e : Port.Env d w) (k : Nat) (l : Limits)
    (s t : Machine w) (n : Nat) (calls : Nat := 0) : Prop :=
  ∀ ⦃u i c⦄, Exec p e.oracle e.ρ e.bits k l t u i c →
    Exec p e.oracle e.ρ e.bits k l s u (i+n) (c+calls)

variable {p : NormANN.Program} {e : Port.Env d w} {k : Nat} {l : Limits}
    {s t u : Machine w} {n m a b : Nat} {event : Option (Access w)}

theorem Walk.trans (h : Walk p e k l s t n a) (g : Walk p e k l t u m b) :
    Walk p e k l s u (n+m) (a+b) := by
  intro z i c hz
  simpa only [Nat.add_assoc,Nat.add_comm m n,Nat.add_comm b a] using! h (g hz)

theorem Walk.single (h : WordRam.Step p.code e.ρ s t event)
    (perm : Permitted l k event) : Walk p e k l s t 1 := by
  intro z i c ht
  have hu := Port.Path.unmarked (p := p) (e := e) h
  have tick' : tick p e.oracle e.ρ s = .next t event := by simp [tick,hu]; exact h
  simpa only [hu,Bool.false_eq_true,ite_false] using! Exec.next tick' perm (by simp [hu]) ht

theorem Walk.plain {trace : List (Access w)} (h : WordRam.Steps p.code e.ρ n s t trace)
    (perm : ∀ x ∈ trace, Permitted l k (some x)) : Walk p e k l s t n := by
  induction h with
  | refl => exact by intro _ _ _ h; exact h
  | @cons s t event n u log step tail ih =>
    rw [List.forall_mem_append] at perm
    have he : Permitted l k event := by
      cases event with
      | none => trivial
      | some x => exact perm.1 _ (by simp)
    simpa only [Nat.add_comm 1] using! (Walk.single (p := p) (e := e) step he).trans (ih perm.2)

/-- The first three instructions give the entry its argument, SP and limit.
    The compiler handles the complete checked call through the prologue. -/
def configure (offset space : Nat) : Code :=
  [.mov (entryArgument 0) (.reg 11), .add sp (.reg 11) (.imm offset),
   .add limit (.reg sp) (.imm space)]

def invoke (source : Port.Program) (id offset space : Nat) : Code :=
  configure offset space ++ (prefixCode (source.frames id) 1 ++
    installCode (source.frames id) (source.entries 3 id))

theorem invoke_length (source : Port.Program) (id offset space : Nat) :
    (invoke source id offset space).length = 13 := rfl

theorem configure_steps {ctx offset space : Nat}
    (hc : CodeAt p.code s.pc (configure offset space)) (hctx : s.regs 11 = word w ctx) :
    ∃ t, Walk p e k l s t 3 ∧ t.pc = s.pc+3 ∧ t.mem = s.mem ∧
      t.regs 12 = word w ctx ∧ t.regs sp = word w (ctx+offset) ∧
      t.regs limit = word w (ctx+offset+space) := by
  let s₁ := s.put (entryArgument 0) (s.regs 11)
  let s₂ := s₁.put sp (s.regs 11+word w offset)
  let t := s₂.put limit (s₂.regs sp+word w space)
  have hs : WordRam.Steps p.code e.ρ 3 s t [] := by
    refine .cons (t := s₁) (a := none) ?_
      (.cons (t := s₂) (a := none) ?_ (.cons (a := none) ?_ (.refl _)))
    all_goals unfold WordRam.Step WordRam.step
    · rw [hc.head]; rfl
    · rw [show s₁.pc = s.pc+1 from rfl,hc.tail.head]; rfl
    · rw [show s₂.pc = s.pc+1+1 from rfl,hc.tail.tail.head]; rfl
  have hsp : t.regs sp = word w (ctx+offset) := by
    change s.regs 11+word w offset = _
    rw [hctx,WordRam.word_add]
  refine ⟨t,Walk.plain hs (by simp),rfl,rfl,hctx,hsp,?_⟩
  change t.regs sp + word w space = _
  rw [hsp,WordRam.word_add]

structure Reservation (e : Port.Env d w) (k : Nat) (l : Limits) (ctx offset space : Nat) : Prop where
  stack : e.stack = ⟨ctx+offset,space⟩
  words : e.words = l.words
  low : k ≤ e.stack.base
  high : e.stack.base+e.stack.size ≤ e.words
  fits : e.stack.Fits w

/-- Enter a one-argument function at any adapter PC. The result includes the
    restored stack pointer, caller-visible memory, and all instruction charges
    up to (but excluding) the continuation. -/
theorem launch {source : Port.Program} {id offset space ctx work peak : Nat}
    {f : RamLang.Function} {post : Post d w}
    (linked : Linked source 3 1 p) (fit : source.FitsAt 3 p w)
    (code : CodeAt p.code s.pc (invoke source id offset space)) (ret : s.pc+13 < modulus w)
    (hctx : s.regs 11 = word w ctx) (reserve : Reservation e k l ctx offset space)
    (lookup : source.table.functions[id]? = some f) (regular : id ≠ source.id)
    (arity : f.parameters.length = 1) (room : f.frameSize ≤ space)
    (body : Contract source e (space-f.frameSize) f.body
      (some (word w ctx) :: List.replicate f.locals.length none) s.mem post work peak)
    (ok : ∀ flow out xs, post flow out xs → (∃ v, flow = .returned v) ∧ Safe e k l xs) :
    ∃ t n out xs, Walk p e k l s t n (requests xs).length ∧ n ≤ 15+work ∧
      (requests xs).length ≤ n ∧ t.pc = s.pc+13 ∧ t.regs sp = word w (ctx+offset) ∧
      post (.returned (t.regs result)) out xs ∧ ApplicationMemory e.stack out t.mem := by
  obtain ⟨r,init,rpc,rm,rarg,rsp,rlimit⟩ := configure_steps (e := e) (k := k) (l := l) code.prefix hctx
  obtain ⟨hf,_,hc⟩ := linked.body lookup
  rw [bodyCode,ite_eq_right regular] at hc
  have setup : CodeAt p.code r.pc (prefixCode f.frameSize f.parameters.length ++
      installCode f.frameSize (source.entries 3 id)) := by
    rw [arity,rpc,←hf]
    exact code.suffix
  have eq := reserve.stack
  obtain ⟨t,tr,steps,tpc,frame,proj,bound⟩ := setup_at (rho := e.ρ) setup hc.prefix
    (by rw [eq]; exact rsp) (by rw [eq]; exact rlimit) reserve.fits (by rw [eq]; exact room)
  have he : entryValues r f.parameters.length = [word w ctx] := by rw [arity,←rarg]; rfl
  have linkEq : r.pc+8+2*f.parameters.length = s.pc+13 := by rw [rpc,arity]
  rw [he,linkEq,rm] at frame
  obtain ⟨flow,out,xs,i,j,run,hpost,ht,_⟩ := body
  obtain ⟨⟨v,rfl⟩,sep,safe⟩ := ok _ _ _ hpost
  have cap : space-f.frameSize = e.stack.base+e.stack.size-
      (e.stack.base+2+(some (word w ctx) :: List.replicate f.locals.length none).length) := by
    simp only [eq,RamLang.Function.frameSize,RamLang.Function.slots,arity,List.length_cons,
      List.length_replicate]
    omega
  obtain ⟨u,tr',hu⟩ := simulation linked fit run sep _ _ _ t frame cap ret (by rw [tpc]; exact hc.suffix)
  obtain ⟨upc,_,usp,ures,_,app⟩ := hu.post
  have pref := Port.Path.silent (e := e) (p := p) steps bound proj
  have both := (pref.mono (top' := e.stack.base+f.frameSize+j) (by omega)).trans
    (hu.execution.mono (by
      simp only [RamLang.Function.frameSize,RamLang.Function.slots,arity,List.length_cons,
        List.length_replicate]
      omega))
  have exec : Walk p e k l r u (10+2*f.parameters.length+i) (requests xs).length :=
    by
      intro z time calls tail
      exact both.run (u := z) (m := time) (c := calls) reserve.words reserve.low reserve.high safe tail
  rw [eq] at usp
  refine ⟨u,3+(10+2*f.parameters.length+i),out,xs,by simpa only [Nat.zero_add] using! init.trans exec,by omega,?_,upc,usp,ures.symm ▸ hpost,app⟩
  have := hu.execution.calls
  omega

end NormANN.Source.Adapter
