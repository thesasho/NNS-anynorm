import NormANN.Parity
namespace NormANN.Cut
noncomputable section

def ψ (x : ℝ) := x*|x|

theorem scalar (x y : ℝ) :
    (x-y)^2/2 ≤ |ψ x - ψ y| ∧ |ψ x - ψ y| ≤ |x-y| *(|x|+|y|) := by
  constructor
  · unfold ψ
    have h := le_abs_self (x*|x| - y*|y|)
    have k := neg_le_abs (x*|x| - y*|y|)
    rcases le_total x y with hxy|hxy <;>
      rcases le_total 0 x with a|a <;> rcases le_total 0 y with b|b <;>
      simp only [abs_of_nonneg,abs_of_nonpos,a,b] at h k ⊢ <;>
      nlinarith [sq_nonneg (x+y)]
  · calc
      _ = |(x-y) * |x|  + y*(|x| - |y|)| := by unfold ψ; congr 1; ring
      _ ≤ |(x-y) * (|x|)| + |y*(|x| - |y|)| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul,abs_mul,abs_abs,mul_add,mul_comm |x-y| |y|]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) (abs_nonneg y))

variable {I : Type*} [Fintype I]
abbrev E (I : Type*) := EuclideanSpace ℝ I
def sigma (a b : E I) := (∑ i, |ψ (a i) - ψ (b i)|)/16

theorem square (a : E I) : ∑ i, |ψ (a i)| = ‖a‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [ψ,abs_mul,sq,Real.norm_eq_abs]

theorem lower (a b : E I) : ‖a-b‖^2/32 ≤ sigma a b := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (scalar (a i) (b i)).1)
  simp only [← Finset.sum_div] at h
  simp only [sigma,EuclideanSpace.norm_sq_eq,PiLp.sub_apply,Real.norm_eq_abs,sq_abs]
  linarith

theorem half {a b : E I} (ha : ‖a‖ ≤ 2) (hb : ‖b‖ ≤ 2) : sigma a b ≤ 1/2 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => abs_sub (ψ (a i)) (ψ (b i)))
  rw [Finset.sum_add_distrib,square,square] at h
  unfold sigma; nlinarith [norm_nonneg a,norm_nonneg b]

theorem cauchy (a b : E I) : ∑ i, |a i| *|b i| ≤ ‖a‖*‖b‖ := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |a i|) (fun i => |b i|)
  simp only [← Real.norm_eq_abs, ← EuclideanSpace.norm_sq_eq, Real.sqrt_sq (norm_nonneg _)] at h
  simpa only [Real.norm_eq_abs] using! h

theorem upper {a b : E I} (ha : ‖a‖ ≤ 2) (hb : ‖b‖ ≤ 2) : sigma a b ≤ ‖a-b‖/4 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (scalar (a i) (b i)).2)
  simp only [mul_add,Finset.sum_add_distrib] at h
  have h1 := cauchy (a-b) a
  have h2 := cauchy (a-b) b
  simp only [PiLp.sub_apply] at h1 h2
  unfold sigma; nlinarith [norm_nonneg (a-b)]

theorem triangle (a b c : E I) : sigma a c ≤ sigma a b + sigma b c := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => abs_sub_le (ψ (a i)) (ψ (b i)) (ψ (c i)))
  rw [Finset.sum_add_distrib] at h
  unfold sigma; linarith

theorem sigma_comm (a b : E I) : sigma a b = sigma b a := by simp [sigma,abs_sub_comm]

theorem robust {a b x y : E I} (ha : ‖a‖ ≤ 2) (hb : ‖b‖ ≤ 2)
    (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) :
    |sigma x y - sigma a b| ≤ (‖x-a‖+‖y-b‖)/4 := by
  have h := upper hx ha
  have h' := upper hy hb
  have u := triangle x a y
  have v := triangle a b y
  have w := triangle a x b
  rw [sigma_comm b y] at v
  rw [sigma_comm a x] at w
  apply abs_le.mpr
  constructor <;> linarith [triangle x y b]

end
end NormANN.Cut
