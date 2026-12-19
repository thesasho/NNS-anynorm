import NormANN.Source.Compiler.Capture
import NormANN.Source.Proof.Layout

namespace NormANN.Source.Adapter
open WordRam RamLang RamLang.Compiler Port Sizing

def locate (build : Bool) : Code :=
  if build then
    [.mul 11 (.imm 4) (.reg 1), .mul 11 (.reg 11) (.reg 0)]
  else
    [.mul 8 (.imm 4) (.reg 1), .add 11 (.reg 5) (.reg 8), .add 11 (.reg 11) (.reg 8)]

def relocate : Code :=
  [.sub 10 (.reg 0) (.imm 14), .load 11 (.reg 10),
   .mul 11 (.imm 18) (.reg 11), .add 11 (.reg 4) (.reg 11),
   .add 8 (.reg 10) (.imm 1), .load 8 (.reg 8),
   .mul 8 (.imm 4) (.reg 8), .add 11 (.reg 11) (.reg 8)]

def initialBase (s : Shape) (build : Bool) := if build then s.inputWords else context s false

variable {s : Shape} {p : NormANN.Program} {e : Port.Env s.d s.w}
    {k : Nat} {l : Limits} {build : Bool} {r : Machine s.w}

theorem locate_steps (hc : CodeAt p.code r.pc (locate build))
    (h : r.regs = (s.start (protect s build) r.mem).regs) :
    ∃ t, Walk p e k l r t (locate build).length ∧ t.pc = r.pc+(locate build).length ∧
      t.mem = r.mem ∧ t.regs 11 = word s.w (initialBase s build) ∧
      ∀ i, i < 6 → t.regs (inputReg i) = r.regs (inputReg i) := by
  let a := word s.w (4*s.d)
  have d : word s.w 4 * r.regs 1 = a := by rw [h]; exact word_mul _ _
  cases build with
  | true =>
    let x := r.put 11 a
    let t := x.put 11 (a*r.regs 0)
    have hs : WordRam.Steps p.code e.ρ 2 r t [] := by
      refine .cons (t := x) (a := none) ?_ (.cons (a := none) ?_ (.refl _))
      · unfold WordRam.Step WordRam.step
        rw [hc.head]
        change StepResult.next (r.put 11 (word s.w 4 * r.regs 1)) none = _
        rw [d]
      · unfold WordRam.Step WordRam.step
        rw [show x.pc = r.pc+1 from rfl,hc.tail.head]
        rfl
    refine ⟨t,Walk.plain hs (by simp),rfl,rfl,?_,?_⟩
    · change a*r.regs 0 = _
      rw [h]
      exact word_mul _ _
    · intro i _
      have hne : inputReg i ≠ 11 := by simp [inputReg,Fin.ext_iff]; omega
      simp only [t,x,State.put,update_other _ _ _ _ hne]
  | false =>
    let x := r.put 8 a
    let y := x.put 11 (r.regs 5+a)
    let t := y.put 11 (r.regs 5+a+a)
    have hs : WordRam.Steps p.code e.ρ 3 r t [] := by
      refine .cons (t := x) (a := none) ?_ (.cons (t := y) (a := none) ?_
        (.cons (a := none) ?_ (.refl _)))
      · unfold WordRam.Step WordRam.step
        rw [hc.head]
        change StepResult.next (r.put 8 (word s.w 4 * r.regs 1)) none = _
        rw [d]
      · unfold WordRam.Step WordRam.step
        rw [show x.pc = r.pc+1 from rfl,hc.tail.head]
        rfl
      · unfold WordRam.Step WordRam.step
        rw [show y.pc = r.pc+1+1 from rfl,hc.tail.tail.head]
        rfl
    refine ⟨t,Walk.plain hs (by simp),rfl,rfl,?_,?_⟩
    · change r.regs 5+a+a = _
      rw [h]
      change word s.w s.keep + word s.w (4*s.d) + word s.w (4*s.d) = _
      rw [WordRam.word_add,WordRam.word_add]
      rfl
    · intro i _
      have h₈ : inputReg i ≠ 8 := by simp [inputReg,Fin.ext_iff]; omega
      have h₁₁ : inputReg i ≠ 11 := by simp [inputReg,Fin.ext_iff]; omega
      simp only [t,y,x,State.put,update_other _ _ _ _ h₈,update_other _ _ _ _ h₁₁]

theorem relocate_steps (hc : CodeAt p.code r.pc relocate)
    (sp : r.regs 0 = word s.w (s.inputWords+14)) (res : r.regs 4 = word s.w s.keep)
    (inputs : Inputs s (word s.w s.inputWords) r.mem)
    (hi : s.inputWords+14 ≤ l.words) (fit : l.words ≤ modulus s.w) :
    ∃ t, Walk p e k l r t 8 ∧ t.pc = r.pc+8 ∧ t.mem = r.mem ∧
      t.regs 11 = word s.w (context s true) ∧ t.regs 10 = word s.w s.inputWords := by
  let c := word s.w s.inputWords
  let x₁ := r.put 10 c
  let x₂ := x₁.put 11 (r.mem c)
  let x₃ := x₂.put 11 (word s.w 18 * r.mem c)
  let x₄ := x₃.put 11 (r.regs 4 + word s.w 18 * r.mem c)
  let x₅ := x₄.put 8 (c+word s.w 1)
  let x₆ := x₅.put 8 (r.mem (c+word s.w 1))
  let x₇ := x₆.put 8 (word s.w 4 * r.mem (c+word s.w 1))
  let t := x₇.put 11 (x₄.regs 11 + x₇.regs 8)
  have hs : WordRam.Steps p.code e.ρ 8 r t
      [.dataRead c (r.mem c),.dataRead (c+word s.w 1) (r.mem (c+word s.w 1))] := by
    refine .cons (t := x₁) (a := none) ?_
      (.cons (t := x₂) (a := some (.dataRead c (r.mem c))) ?_
      (.cons (t := x₃) (a := none) ?_ (.cons (t := x₄) (a := none) ?_
      (.cons (t := x₅) (a := none) ?_
      (.cons (t := x₆) (a := some (.dataRead (c+word s.w 1) (r.mem (c+word s.w 1)))) ?_
      (.cons (t := x₇) (a := none) ?_ (.cons (a := none) ?_ (.refl _))))))))
    all_goals unfold WordRam.Step WordRam.step
    · rw [hc.head]
      change StepResult.next (r.put 10 (r.regs 0 - word s.w 14)) none = _
      have pos : 0 < s.inputWords := Nat.mul_pos (Nat.mul_pos (by decide) s.hd) s.hn
      rw [sp,word_sub _ _ (by omega) (by omega),Nat.add_sub_cancel]
    · rw [show x₁.pc = r.pc+1 from rfl,hc.tail.head]; rfl
    · rw [show x₂.pc = r.pc+2 from rfl,hc.tail.tail.head]; rfl
    · rw [show x₃.pc = r.pc+3 from rfl,hc.tail.tail.tail.head]; rfl
    · rw [show x₄.pc = r.pc+4 from rfl,hc.tail.tail.tail.tail.head]; rfl
    · rw [show x₅.pc = r.pc+5 from rfl,hc.tail.tail.tail.tail.tail.head]; rfl
    · rw [show x₆.pc = r.pc+6 from rfl,hc.tail.tail.tail.tail.tail.tail.head]; rfl
    · rw [show x₇.pc = r.pc+7 from rfl,hc.tail.tail.tail.tail.tail.tail.tail.head]; rfl
  refine ⟨t,Walk.plain hs ?_,rfl,rfl,?_,rfl⟩
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · change (word s.w s.inputWords).toNat < l.words
      rw [word_toNat_of_lt (by omega)]
      omega
    · change (word s.w s.inputWords + word s.w 1).toNat < l.words
      rw [WordRam.word_add,word_toNat_of_lt (by omega)]
      omega
  · change r.regs 4 + word s.w 18 * r.mem c + word s.w 4 * r.mem (c+word s.w 1) = _
    unfold c
    rw [res,inputs.n,inputs.d,word_mul,word_mul,WordRam.word_add,WordRam.word_add]
    rfl

end NormANN.Source.Adapter
