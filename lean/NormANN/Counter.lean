import NormANN.Control
namespace NormANN.Asm
open WordRam

def State.counters (s : State w) (x a : ℕ) := (s.set 14 (word w x)).set 15 (word w a)

@[simp] theorem set_reg (s : State w) (i : R) (x : Word w) : (s.set i x).regs i = x :=
  update_same _ _ _

@[simp] theorem set_other (s : State w) (i j : R) (x : Word w) (h : j ≠ i) :
    (s.set i x).regs j = s.regs j := update_other _ _ _ _ h

theorem counter_update (s : State w) (x a y b : ℕ) :
    (s.counters x a).counters y b = s.counters y b := by
  unfold State.counters State.set
  simp only
  rw [update_comm _ 15 14 _ _ (by decide), update_shadow,update_shadow]

def countLoop (r : ℕ) : Block :=
  .loop ⟨.eq,.reg 14,.imm 0⟩
    ((Block.op (.shr 14 (.reg 14) (.imm r))).seq (.op (.add 15 (.reg 15) (.imm 1))))

theorem count_step {x : ℕ} (hx : 0 < x) (hr : 0 < r) :
    Nat.clog (2^r) (x+1) = Nat.clog (2^r) (x/2^r+1)+1 := by
  have hp := one_lt_pow₀ (by decide : 1 < 2) hr.ne'
  rw [Nat.clog_of_two_le hp (by omega : 2 ≤ x+1),show x+1+2^r-1=x+2^r by omega,
    Nat.add_div_right _ (by positivity)]

theorem count_run (e : Env d w) (s : State w) (hr : 0 < r) (hr' : r < modulus w)
    (x a : ℕ) (hx : x < modulus w) :
    RunsBlock e (countLoop r) (s.counters x a)
      (s.counters 0 (a+Nat.clog (2^r) (x+1))) (4*Nat.clog (2^r) (x+1)+1) := by
  induction x using Nat.strong_induction_on generalizing a with
  | h x ih =>
    by_cases hz : x = 0
    · subst x
      simp only [Nat.clog_one_right,Nat.mul_zero,Nat.add_zero,zero_add]
      apply RunsBlock.stop
      simp [Test.eval,Comparison.test,Operand.eval,State.counters]
    have hlt : x/2^r < x := Nat.div_lt_self (by omega) (one_lt_pow₀ (by decide) hr.ne')
    have he : unsignedShiftRight (word w x) (word w r) = word w (x/2^r) := by
      rw [unsignedShiftRight,word_toNat_of_lt hx,word_toNat_of_lt hr',Nat.shiftRight_eq_div_pow]
    let z := s.counters x a
    have run : RunsBlock e
        ((Block.op (.shr 14 (.reg 14) (.imm r))).seq (.op (.add 15 (.reg 15) (.imm 1))))
        z (s.counters (x/2^r) (a+1)) 2 := by
      have ht := (RunsBlock.shr (e := e) (s := z) 14 (.reg 14) (.imm r)).seq
        (RunsBlock.add 15 (.reg 15) (.imm 1))
      have hz' : z.regs 14 = word w x := by simp [z,State.counters]
      have ha : z.regs 15 = word w a := by simp [z,State.counters]
      simp only [Operand.eval,set_other (h := show (15:R) ≠ 14 by decide),hz',ha,he,word_add] at ht
      rw [← counter_update s x a (x/2^r) (a+1)]
      exact ht
    have htest : (Test.mk .eq (.reg 14) (.imm 0)).eval z = false := by
      have hne : word w x ≠ word w 0 :=
        (word_eq_iff_of_lt hx (by unfold modulus; positivity)).not.mpr hz
      simp [Test.eval,Comparison.test,Operand.eval,z,State.counters,hne]
    have ht := RunsBlock.more htest run (ih _ hlt (a+1) (hlt.trans hx))
    rw [count_step (by omega : 0 < x) hr,
      show a+(Nat.clog (2^r) (x/2^r+1)+1)=a+1+Nat.clog (2^r) (x/2^r+1) by omega]
    exact ht.weaken (by omega)

def divLoop : Block :=
  .loop ⟨.lt,.reg 14,.reg 2⟩
    ((Block.op (.sub 14 (.reg 14) (.reg 2))).seq (.op (.add 15 (.reg 15) (.imm 1))))

theorem div_run (e : Env d w) (s : State w) (hk : 0 < k) (hk' : k < modulus w)
    (hs : s.regs 2 = word w k) (x a : ℕ) (hx : x < modulus w) :
    RunsBlock e divLoop (s.counters x a)
      (s.counters (x%k) (a+x/k)) (4*(x/k)+1) := by
  induction x using Nat.strong_induction_on generalizing a with
  | h x ih =>
    by_cases hz : x < k
    · rw [Nat.div_eq_of_lt hz,Nat.mod_eq_of_lt hz,Nat.add_zero,Nat.mul_zero,zero_add]
      apply RunsBlock.stop
      simp [Test.eval,Comparison.test,Operand.eval,State.counters,hs,word_toNat_of_lt hx,
        word_toNat_of_lt hk',hz]
    have hlt : x-k < x := by omega
    let z := s.counters x a
    have run : RunsBlock e
        ((Block.op (.sub 14 (.reg 14) (.reg 2))).seq (.op (.add 15 (.reg 15) (.imm 1))))
        z (s.counters (x-k) (a+1)) 2 := by
      have ht := (RunsBlock.sub (e := e) (s := z) 14 (.reg 14) (.reg 2)).seq
        (RunsBlock.add 15 (.reg 15) (.imm 1))
      have hz' : z.regs 14 = word w x := by simp [z,State.counters]
      have ha : z.regs 15 = word w a := by simp [z,State.counters]
      have hk2 : z.regs 2 = word w k := by simp [z,State.counters,hs]
      simp only [Operand.eval,set_other (h := show (15:R) ≠ 14 by decide),hz',ha,hk2,
        word_sub x k hk' (by omega),word_add] at ht
      rw [← counter_update s x a (x-k) (a+1)]
      exact ht
    have htest : (Test.mk .lt (.reg 14) (.reg 2)).eval z = false := by
      simp only [Test.eval,Comparison.test,Operand.eval,z,State.counters,
        set_other (h := show (14:R) ≠ 15 by decide),set_other (h := show (2:R) ≠ 15 by decide),
        set_other (h := show (2:R) ≠ 14 by decide),set_reg,hs,word_toNat_of_lt hx,word_toNat_of_lt hk']
      simp [hz]
    have ht := RunsBlock.more htest run (ih _ hlt (a+1) (hlt.trans hx))
    rw [Nat.div_eq_sub_div hk (by omega : k ≤ x),Nat.mod_eq_sub_mod (by omega : k ≤ x),
      show a+((x-k)/k+1)=a+1+(x-k)/k by omega]
    exact ht.weaken (by omega)

end NormANN.Asm
