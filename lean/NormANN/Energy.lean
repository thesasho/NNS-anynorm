import NormANN.Minimizer
namespace NormANN
noncomputable section

abbrev Image (d l : ℕ) := EuclideanSpace ℝ (Fin l × Fin d)

def pack (f : Fin l → Vec d) : Image d l :=
  WithLp.toLp 2 fun i => f i.1 i.2

theorem pack_energy (f : Fin l → Vec d) : ‖pack f‖^2 = ∑ i, ‖f i‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => (EuclideanSpace.norm_sq_eq (f i)).symm

theorem pack_distance (f g : Fin l → Vec d) :
    ‖pack f - pack g‖^2 = ∑ i, ‖f i - g i‖^2 :=
  pack_energy (fun i => f i - g i)

namespace John
variable (N : John d)

def H (s : ℝ) (v : Vec d) := N.J s v (N.prox s v)
def F (l : ℕ) (v : Vec d) := pack (fun i : Fin l => N.prox (2^i.val) v)

theorem H_nonneg (s : ℝ) (v : Vec d) : 0 ≤ N.H s v :=
  add_nonneg (N.nonneg _) (by positivity)

theorem H_upper (s : ℝ) (v : Vec d) : N.H s v ≤ N v := by
  simpa [J] using! N.minimal s v 0

theorem scale_left (s : ℝ) (v : Vec d) :
    N.H (s/2) v - N.H s v ≤ 3/2 * ‖N.prox s v‖^2 := by
  have h : N.H (s/2) v ≤ N.J (s/2) v ((2:ℝ) • N.prox s v) := N.minimal _ _ _
  rw [J, smul_smul, div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  change N.H (s/2) v - N.J s v (N.prox s v) ≤ _
  rw [J]; linarith

theorem scale_right (s : ℝ) (v : Vec d) :
    3/8 * ‖N.prox s v‖^2 ≤ N.H s v - N.H (s*2) v := by
  have h : N.H (s*2) v ≤ N.J (s*2) v ((1/2:ℝ) • N.prox s v) := N.minimal _ _ _
  rw [J, smul_smul, show s*2*(1/2) = s by ring, norm_smul,
    Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at h
  change _ ≤ N.J s v (N.prox s v) - N.H (s*2) v
  rw [J]; linarith

theorem F_energy (l : ℕ) (v : Vec d) :
    ‖N.F l v‖^2 = ∑ i ∈ Finset.range l, ‖N.prox (2^i) v‖^2 := by
  rw [F, pack_energy, ← Fin.sum_univ_eq_sum_range]

theorem energy (l : ℕ) (v : Vec d) :
    2/3 * (N.H (1/2) v - N.H (2^l/2) v) ≤ ‖N.F l v‖^2 ∧
    ‖N.F l v‖^2 ≤ 8/3 * N v := by
  rw [N.F_energy]
  have h := Finset.sum_le_sum (s := Finset.range l)
    (fun i _ => N.scale_left (2^i) v)
  have g := Finset.sum_le_sum (s := Finset.range l)
    (fun i _ => N.scale_right (2^i) v)
  rw [← Finset.mul_sum] at h g
  have e := Finset.sum_range_sub' (fun i => N.H (2^i/2) v) l
  have f := Finset.sum_range_sub' (fun i => N.H (2^i) v) l
  simp only [pow_zero,pow_succ,mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)] at e f
  rw [e] at h
  rw [f] at g
  constructor
  · linarith
  · linarith [N.H_nonneg (2^l) v, N.H_upper 1 v]

theorem endpoint (v : Vec d) (hv : N v = 1) :
    1/2 ≤ ‖N.F (levels d) v‖^2 := by
  have lo : 7/8 ≤ N.H (1/2) v := by
    let a := N.prox (1/2) v
    have h := N.triangle v ((1/2:ℝ) • a)
    rw [N.smul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at h
    change _ ≤ N (v - (1/2:ℝ) • a) + ‖a‖^2/2
    linarith [N.upper a,sq_nonneg (‖a‖-1/2)]
  let s := (2:ℝ)^levels d / 2
  have hs : 0 < s := by unfold s; positivity
  have hs2 : 4*(d:ℝ) ≤ s^2 := by
    unfold s levels
    rw [pow_succ (2:ℝ) (Nat.clog 4 (4*d)), mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0),
        ← pow_mul, Nat.mul_comm _ 2, pow_mul, show (2:ℝ)^2 = 4 by norm_num]
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 4) (4*d)
  have hi : N.H s v ≤ 1/8 := by
    apply (N.minimal s v (s⁻¹ • v)).trans
    rw [J, smul_inv_smul₀ hs.ne',sub_self,N.zero,zero_add,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs), mul_pow, inv_pow, inv_mul_eq_div]
    have hv' := N.lower v
    rw [hv,mul_one] at hv'
    have h := pow_le_pow_left₀ (norm_nonneg _) hv' 2
    rw [Real.sq_sqrt (by positivity)] at h
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), div_le_iff₀ (by positivity)]
    linarith
  exact le_trans (by change (1:ℝ)/2 ≤ 2/3*(N.H (1/2) v - N.H s v); linarith)
    (N.energy (levels d) v).1

theorem F_stability (l : ℕ) (v w : Vec d) :
    ‖N.F l v - N.F l w‖^2 ≤ 2*l*N (v-w) := by
  rw [F,F,pack_distance]
  refine (Finset.sum_le_card_nsmul _ _ (2 * N (v-w))
    (fun i _ => N.stability _ v w)).trans ?_
  simp; linarith

end John
end
end NormANN
