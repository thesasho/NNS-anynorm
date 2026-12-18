import NormANN.Decide
namespace NormANN.Asm
open WordRam Exp
set_option maxRecDepth 4096

def shiftCounter := (assign 25 (var 25*2)).seq (assign 26 (op .shr (var 26) 1))
def maskLoop := repeatWhile (var 26) shiftCounter
def mask := ((assign 25 1).seq (assign 26 (var 22-1))).seq maskLoop

theorem mask_loop (c : Context d w) (hw : 1 < modulus w) (r : ℕ) (hr : r < modulus w)
    (a : ℕ) (m : Store w) (ha : m.loc 25 = word w a) (hm : m.loc 26 = word w r) :
    ∃ t, Steps c maskLoop m t (3*r+1) ∧ Keep m t 25 ∧ t.loc 25 = word w (a * 2^Nat.clog 2 (r+1)) := by
  induction r using Nat.strong_induction_on generalizing m a with
  | h r ih =>
    by_cases hz : r = 0
    · subst r
      have h0 : (var 26).eval m = 0 := hm
      simp only [Nat.clog_one_right,pow_zero,mul_one,mul_zero,zero_add]
      exact ⟨_,(Run.stop (by decide) h0).steps,.refl ..,ha⟩
    have guard : (var 26).eval m ≠ 0 := by rw [var_eval,hm]; exact word_ne (by omega) hr
    have h1 := Run.set c m 25 (var 25*2) (word w (a*2)) (by decide)
      (by rw [mul_eval,var_eval,ha,nat_eval,word_mul])
    let s := m.set 25 (word w (a*2))
    have h2 := Run.set c s 26 (op .shr (var 26) 1) (word w (r/2)) (by decide) (by
      change unsignedShiftRight (s.loc 26) (word w 1) = _
      unfold s; rw [Store.other _ 25 26 _ (by decide),hm,unsignedShiftRight,word_toNat_of_lt hr,
        word_toNat_of_lt hw,Nat.shiftRight_eq_div_pow,pow_one])
    have ht : Keep m (s.set 26 (word w (r/2))) 25 :=
      (Keep.set m 25 _ (by decide : 25 ≤ (25:Slot).val)).save 26 _ (by decide)
    obtain ⟨v,hv,hk,he⟩ := ih (r/2) (by omega) (by omega) (a*2) (s.set 26 _)
      ((Store.other _ 26 25 _ (by decide)).trans (Store.here ..)) (Store.here ..)
    have run := Steps.more (by decide) guard (h1.seq h2).steps hv
    refine ⟨_,run.weaken (by omega),ht.trans hk le_rfl,?_⟩
    have hx := count_step (x := r) (by omega) (by decide : 0 < 1)
    rw [pow_one] at hx
    rw [he,hx,pow_succ',mul_assoc]

theorem mask_run (c : Context d w) (m : Store w) (h : m.loc 22 = word w r)
    (hr : 0 < r) (fit : r < modulus w) :
    ∃ t, Steps c mask m t (3*r+3) ∧ Keep m t 25 ∧ t.loc 25 = word w (2^Nat.clog 2 r) := by
  have h1 := Run.set c m 25 1 (word w 1) (by decide) rfl
  let s := m.set 25 (word w 1)
  have h2 := Run.set c s 26 (var 22-1) (word w (r-1)) (by decide) (by
    unfold s; rw [sub_eval,var_eval,Store.other _ 25 22 _ (by decide),h,nat_eval,
      word_sub r 1 (by omega) hr])
  obtain ⟨t,ht,hk,he⟩ := mask_loop c (by omega) (r-1) (by omega) 1 (s.set 26 (word w (r-1)))
    ((Store.other _ 26 25 _ (by decide)).trans (Store.here ..)) (Store.here ..)
  rw [Nat.sub_add_cancel hr,one_mul] at he
  exact ⟨_,((h1.seq h2).steps.seq ht).weaken (by omega),
    ((Keep.set m 25 _ (by decide : 25 ≤ (25:Slot).val)).save 26 _ (by decide)).trans hk le_rfl,he⟩

theorem mask_fit (hr : 0 < r) (fit : 4096*r < modulus w) : 2^Nat.clog 2 r < modulus w := by
  by_cases h : r = 1
  · rw [h,Nat.clog_one_right,pow_zero]; omega
  have hp := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega : 1 < r)
  have he := Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < r))
  rw [← he,pow_succ]; omega

end NormANN.Asm
