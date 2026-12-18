import NormANN.Arena
namespace NormANN

theorem units_upper (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (repeatUnits n k)^k ≤ 2^k*n := by
  by_cases he : n = 1
  · subst n
    simp [repeatUnits,Nat.div_eq_of_lt (by omega : k-1 < k),Nat.one_le_pow _ 2 (by decide)]
  have h : 1 < n := by omega
  let l := Nat.clog 2 n
  have hl : 0 < l := Nat.clog_pos (by decide) h
  have hd : (l+k-1)/k*k ≤ k+l.pred :=
    (Nat.div_mul_le_self _ _).trans (by rw [Nat.pred_eq_sub_one]; omega)
  unfold repeatUnits
  rw [← pow_mul]
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) hd).trans ?_
  rw [pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self (by decide) h).le

theorem units_real (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (repeatUnits n k:ℝ) ≤ 2*(n:ℝ)^(1/(k:ℝ)) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show k ≠ 0 by omega)).mp
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ (by positivity),
    Real.rpow_one]
  exact_mod_cast units_upper hn hk

theorem levels_bound (n : ℕ) (hk : 1 ≤ k) :
    height n ≤ 4097*k*repeatUnits n k := by
  let l := Nat.clog 2 n
  have hm := Nat.mod_lt (l+k-1) hk
  have he := Nat.div_add_mod (l+k-1) k
  have ha : l ≤ k*((l+k-1)/k) := by omega
  have hb : l ≤ k*repeatUnits n k :=
    ha.trans (Nat.mul_le_mul_left k Nat.lt_two_pow_self.le)
  have hc : 0 < k*repeatUnits n k := by unfold repeatUnits; positivity
  rw [height,mul_assoc]
  change 4096*l+1 ≤ _
  omega

namespace Shape
variable (s : Shape)
theorem hk1 : 1 ≤ s.k := by have := s.hk; omega

theorem rounds_bound : s.rounds ≤ (repeatUnits s.n s.k)^2 * s.W := by
  have h := s.scale.par
  refine (Nat.mul_le_mul_left _ (levels_bound s.n s.hk1)).trans ?_
  unfold copies
  have hh : 28679*s.k ≤ s.W := by omega
  linarith only [Nat.mul_le_mul_left (repeatUnits s.n s.k ^ 2) hh]

theorem base_bound : s.W ≤ (2*s.d*s.k)^31 := by
  rw [mul_assoc,mul_pow]
  exact (base_le s.hd s.hk1).2.trans (Nat.mul_le_mul_left _ (Nat.le_pow (by decide)))

set_option exponentiation.threshold 4096 in
theorem local_bound {i : ℕ} (hi : i ≤ 130) : s.W^i ≤ (2*s.d*s.k)^4096 := by
  refine (Nat.pow_le_pow_left s.base_bound i).trans ?_
  rw [← pow_mul]
  refine Nat.pow_le_pow_right (Nat.mul_pos (Nat.mul_pos (by decide) s.hd) s.hk1) ?_
  exact (Nat.mul_le_mul_left 31 hi).trans (by decide)

theorem work_bound {ε : ℝ} (he : 0 < ε) (hk : s.k = ⌈2/ε⌉₊) :
    (s.work:ℝ) ≤ (s.n:ℝ)^ε * ((2*s.d:ℝ)*s.k)^4096 := by
  have hn : (1:ℝ) ≤ s.n := by exact_mod_cast s.hn
  have hk' : (0:ℝ) < s.k := by exact_mod_cast s.hk1
  have hε : 1/(s.k:ℝ) * (2:ℕ) ≤ ε := by
    have ht : 2/ε ≤ (s.k:ℝ) := hk ▸ Nat.le_ceil _
    have hl := (div_le_iff₀ he).mp ht
    push_cast
    field_simp
    linarith
  have hu : (repeatUnits s.n s.k:ℝ)^2 ≤ 4*(s.n:ℝ)^ε := by
    refine (pow_le_pow_left₀ (by positivity) (units_real s.hn s.hk1) 2).trans ?_
    rw [mul_pow,← Real.rpow_mul_natCast (by positivity),show (2:ℝ)^2=4 by norm_num]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn hε) (by norm_num)
  have hA : s.work ≤ repeatUnits s.n s.k ^ 2 * s.W^129 := by
    unfold work
    refine (Nat.mul_le_mul_right _ s.rounds_bound).trans ?_
    rw [mul_assoc,← pow_succ']
  have hB : 4*s.W^129 ≤ (2*s.d*s.k)^4096 := by
    have ha : 16*s.W^129 ≤ s.W^130 := s.scale.absorb (i := 129)
    have hb := s.local_bound (show 130 ≤ 130 by decide)
    omega
  calc
    _ ≤ (repeatUnits s.n s.k:ℝ)^2 * (s.W:ℝ)^129 := by exact_mod_cast hA
    _ ≤ 4*(s.n:ℝ)^ε*(s.W:ℝ)^129 := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = (s.n:ℝ)^ε * (4*(s.W:ℝ)^129) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hB) (by positivity)

end Shape
end NormANN
