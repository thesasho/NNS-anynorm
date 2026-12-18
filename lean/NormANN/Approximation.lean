import NormANN.Growth
namespace NormANN

theorem levels_log (hd : 1 ≤ d) : (levels d:ℝ) ≤ 6*Real.log (2*d) := by
  have h : 1 < 4*d := by omega
  let l := (Nat.clog 4 (4*d)).pred
  have he : levels d = l+2 := by
    unfold levels l
    rw [show (Nat.clog 4 (4*d)).pred + 2 = (Nat.clog 4 (4*d)).pred.succ + 1 by rfl,
      Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide) h)]
  have hp : (4:ℝ)^l < 4*d := by exact_mod_cast Nat.pow_pred_clog_lt_self (by decide : 1 < 4) h
  have ht := Real.log_le_log (by positivity) hp.le
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at hl
  have h2 : 1/2 ≤ Real.log 2 := by linarith
  have hl2 : Real.log 2 ≤ Real.log (2*d) := Real.log_le_log (by norm_num) (by linarith)
  rw [Real.log_pow,show (4:ℝ) = 2^2 by norm_num,Real.log_pow,
    show (2:ℝ)^2*d = 2*(2*d) by ring,Real.log_mul (by norm_num) (by positivity)] at ht
  rw [he,Nat.cast_add,Nat.cast_ofNat]
  norm_num only [Nat.cast_ofNat] at ht
  nlinarith [Nat.cast_nonneg (α := ℝ) l]

namespace Shape
variable (s : Shape)

theorem approx {ε : ℝ} (he : 0 < ε) (he' : ε < 1) (hk : s.k = ⌈2/ε⌉₊)
    {C : ℕ} (hc : 2^55 ≤ C) :
    5*(radius s.d s.k:ℝ) ≤ C * ε⁻¹^2 * Real.log (2*s.d) := by
  have hk' : (s.k:ℝ) ≤ 3*ε⁻¹ := by
    rw [hk]
    refine (Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 2/ε)).le.trans ?_
    field_simp
    linarith
  have hc' : 5*(2:ℝ)^46*6*9 ≤ C := by
    have ht : (2:ℝ)^55 ≤ C := by exact_mod_cast hc
    linarith
  have hd : (1:ℝ) ≤ s.d := by exact_mod_cast s.hd
  have hp := Real.log_nonneg (by linarith : (1:ℝ) ≤ 2*s.d)
  unfold radius
  push_cast
  calc
    _ ≤ 5*(2^46*(6*Real.log (2*s.d))*(3*ε⁻¹)^2) := by gcongr <;> norm_num; exact levels_log s.hd
    _ = 5*2^46*6*9*(ε⁻¹)^2*Real.log (2*s.d) := by ring
    _ ≤ _ := by gcongr

theorem bounds {ε : ℝ} (he : 0 < ε) (he' : ε < 1) (hk : s.k = ⌈2/ε⌉₊)
    {C : ℕ} (hc : 2^55 ≤ C) : s.Bounds s.budget ε C := by
  have hn : (0:ℝ) < s.n := by exact_mod_cast s.hn
  have hbase : 1 ≤ (2*s.d:ℝ)*s.k := by
    have hd : (1:ℝ) ≤ s.d := by exact_mod_cast s.hd
    have hk1 : (1:ℝ) ≤ s.k := by exact_mod_cast s.hk1
    nlinarith
  have hp := pow_le_pow_right₀ hbase ((by decide : 4096 ≤ 2^55).trans hc)
  have hw := (s.work_bound he hk).trans (mul_le_mul_of_nonneg_left hp (by positivity))
  have hb := mul_le_mul_of_nonneg_left hw hn.le
  rw [← mul_assoc] at hb
  have hbr : ((s.n*s.work:ℕ):ℝ) ≤ (s.n:ℝ)^(1+ε)*((2*s.d:ℝ)*s.k)^C := by
    rw [Nat.cast_mul,Real.rpow_add hn,Real.rpow_one]; exact hb
  refine ⟨hbr,(Nat.cast_le.mpr (s.space_bound true)).trans hbr,
    (Nat.cast_le.mpr s.rand_bound).trans hbr,le_rfl,hw,le_rfl,?_,s.approx he he' hk hc⟩
  have hs := s.scratch_bound.trans (s.local_bound (by decide))
  have hs' : ((5*s.d+s.scratch:ℕ):ℝ) ≤ ((2*s.d:ℝ)*s.k)^4096 := by exact_mod_cast hs
  change ((s.space false):ℝ) ≤ (s.keep:ℝ) + _
  simp only [space,Bool.false_eq_true,↓reduceIte]
  push_cast at hs' ⊢
  refine le_trans ?_ (add_le_add le_rfl (hs'.trans hp))
  exact le_of_eq (by ring)

end Shape
end NormANN
