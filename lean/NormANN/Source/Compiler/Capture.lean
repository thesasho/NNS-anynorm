import NormANN.Source.Compiler.Launch

namespace NormANN.Source.Adapter
open WordRam RamLang RamLang.Compiler Port

/-- Input registers are copied into context slots 0..5 on entry.
    Build later relocates the entire initialized context from memory. -/
def inputReg (i : Nat) : Reg 16 := ⟨i%6,by omega⟩

def cell (relocate : Bool) (i : Nat) : Code :=
  if relocate then
    [.add 8 (.reg 11) (.imm i), .add 9 (.reg 10) (.imm i), .load 9 (.reg 9), .store (.reg 8) (.reg 9)]
  else [.add 8 (.reg 11) (.imm i), .store (.reg 8) (.reg (inputReg i))]

def capture (relocate : Bool) : Nat → Code
  | 0 => []
  | n+1 => cell relocate n ++ capture relocate n

def From (relocate : Bool) (src : Nat) (s : Machine w) (i : Nat) : Word w :=
  if relocate then s.mem (word w (src+i)) else s.regs (inputReg i)

variable {p : NormANN.Program} {e : Port.Env d w} {k src dst n : Nat}
    {l : Limits} {s : Machine w} {relocate : Bool}

private theorem cell_step (hc : CodeAt p.code s.pc (cell relocate n))
    (hd : s.regs 11 = word w dst) (lo : k ≤ dst) (hi : dst+n < l.words)
    (fit : l.words ≤ modulus w) (hr : relocate → s.regs 10 = word w src ∧ src+n < l.words) :
    ∃ t, Walk p e k l s t (cell relocate n).length ∧ t.pc = s.pc+(cell relocate n).length ∧
      (∀ i, i ≠ 8 → i ≠ 9 → t.regs i = s.regs i) ∧
      t.mem = update s.mem (word w (dst+n)) (From relocate src s n) := by
  let a := word w (dst+n)
  let b := word w (src+n)
  let s₁ := s.put 8 a
  have first : WordRam.Step p.code e.ρ s s₁ none := by
    have h : p.code[s.pc]? = some (.add 8 (.reg 11) (.imm n)) := by
      cases relocate <;> exact hc.head
    unfold WordRam.Step WordRam.step
    rw [h]
    change StepResult.next (s.put 8 (s.regs 11 + word w n)) none = _
    rw [hd,WordRam.word_add]
  have storeOK (v : Word w) : Permitted l k (some (.dataWrite a v)) := by
    change k ≤ a.toNat ∧ a.toNat < l.words
    unfold a
    rw [word_toNat_of_lt (by omega)]
    omega
  cases relocate with
  | false =>
    let t := { s₁ with pc := s₁.pc+1, mem := update s.mem a (s.regs (inputReg n)) }
    have write : WordRam.Step p.code e.ρ s₁ t (some (.dataWrite a (s.regs (inputReg n)))) := by
      unfold WordRam.Step WordRam.step
      rw [show s₁.pc = s.pc+1 from rfl,hc.tail.head]
      simp only [Operand.eval,s₁,State.put,update_same,update_other _ _ _ _
        (show inputReg n ≠ 8 by simp [inputReg,Fin.ext_iff]; omega)]
      rfl
    refine ⟨t,(Walk.single first trivial).trans (Walk.single write (storeOK _)),rfl,?_,rfl⟩
    intro i hi _
    exact update_other _ _ _ _ hi
  | true =>
    obtain ⟨hs,hb⟩ := hr rfl
    let s₂ := s₁.put 9 b
    let s₃ := s₂.put 9 (s.mem b)
    let t := {s₃ with pc := s₃.pc+1, mem := update s.mem a (s.mem b)}
    have add : WordRam.Step p.code e.ρ s₁ s₂ none := by
      unfold WordRam.Step WordRam.step
      rw [show s₁.pc = s.pc+1 from rfl,hc.tail.head]
      change StepResult.next (s₁.put 9 (s.regs 10 + word w n)) none = _
      rw [hs,WordRam.word_add]
    have read : WordRam.Step p.code e.ρ s₂ s₃ (some (.dataRead b (s.mem b))) := by
      unfold WordRam.Step WordRam.step
      rw [show s₂.pc = s.pc+1+1 from rfl,hc.tail.tail.head]
      rfl
    have write : WordRam.Step p.code e.ρ s₃ t (some (.dataWrite a (s.mem b))) := by
      unfold WordRam.Step WordRam.step
      rw [show s₃.pc = s.pc+1+1+1 from rfl,hc.tail.tail.tail.head]
      rfl
    have readOK : Permitted l k (some (.dataRead b (s.mem b))) := by
      change b.toNat < l.words
      unfold b
      rwa [word_toNat_of_lt (by omega)]
    refine ⟨t,((Walk.single first trivial).trans (Walk.single add trivial)).trans
      ((Walk.single read readOK).trans (Walk.single write (storeOK _))),rfl,?_,rfl⟩
    intro i h₈ h₉
    simp only [t,s₃,s₂,s₁,State.put,update_other _ _ _ _ h₈,update_other _ _ _ _ h₉]

/-- Only the destination slice changes. Copying right to left keeps both
    the lower application memory and the original input cells intact. -/
theorem capture_steps (hc : CodeAt p.code s.pc (capture relocate n))
    (hd : s.regs 11 = word w dst) (lo : k ≤ dst) (hi : dst+n ≤ l.words)
    (fit : l.words ≤ modulus w) (hr : relocate → s.regs 10 = word w src ∧ src+n ≤ dst) :
    ∃ t, Walk p e k l s t (capture relocate n).length ∧
      t.pc = s.pc+(capture relocate n).length ∧ t.regs 11 = word w dst ∧
      (∀ i, i < n → t.mem (word w (dst+i)) = From relocate src s i) ∧
      ∀ a, a.toNat < dst ∨ dst+n ≤ a.toNat → t.mem a = s.mem a := by
  induction n generalizing s with
  | zero =>
    exact ⟨s,by intro _ _ _ h; exact h,rfl,hd,by simp,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨u,walk,pc,regs,mem⟩ := cell_step (e := e) (src := src) hc.prefix hd lo
      (by omega : dst+n < l.words) fit (by intro h; obtain ⟨h₁,h₂⟩ := hr h; exact ⟨h₁,by omega⟩)
    obtain ⟨t,rest,endpc,base,arr,out⟩ := ih (s := u) (by rw [pc]; exact hc.suffix)
      ((regs _ (by decide) (by decide)).trans hd) (by omega) (by
        intro h
        obtain ⟨h₁,h₂⟩ := hr h
        exact ⟨(regs _ (by decide) (by decide)).trans h₁,by omega⟩)
    have ha : (word w (dst+n)).toNat = dst+n := word_toNat_of_lt (by omega)
    rw [capture,List.length_append]
    refine ⟨t,walk.trans rest,by rw [endpc,pc,Nat.add_assoc],base,?_,?_⟩
    · intro i ilt
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ilt) with lt|rfl
      · rw [arr _ lt,From,From]
        split
        · rename_i h
          have := (hr h).2
          rw [mem,update_other]
          exact (word_eq_iff_of_lt (by omega) (by omega)).not.mpr (by omega)
        · exact regs _ (by simp [inputReg,Fin.ext_iff]; omega) (by simp [inputReg,Fin.ext_iff]; omega)
      · rw [out _ (by omega),mem,update_same]
    · intro a h
      rw [out _ (by omega),mem,update_other]
      intro he
      rw [he,ha] at h
      omega

end NormANN.Source.Adapter
