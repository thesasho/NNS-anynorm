import NormANN.Energy

namespace NormANN
open FiniteProbability
noncomputable section
namespace John
variable (N : John d) {R : ℝ}

def clip (R : ℝ) (x : Vec d) := (max R (N x))⁻¹ • x
def G (R : ℝ) (x : Vec d) := N.F (levels d) (N.clip R x)

theorem clip_norm (h : 0 < R) (x : Vec d) :
    N (N.clip R x) = N x / max R (N x) := by
  have p := lt_of_lt_of_le h (le_max_left R (N x))
  rw [clip, N.smul, abs_of_pos (inv_pos.mpr p), inv_mul_eq_div]

theorem clip_le (h : 0 < R) (x : Vec d) : N (N.clip R x) ≤ 1 := by
  rw [N.clip_norm h, div_le_iff₀ (lt_of_lt_of_le h (le_max_left _ _)), one_mul]
  exact le_max_right _ _

theorem clip_ordered (h : 0 < R) (x y : Vec d)
    (ho : max R (N y) ≤ max R (N x)) :
    N (N.clip R x - N.clip R y) ≤ 2/R * N (x-y) := by
  let a := max R (N x)
  let b := max R (N y)
  have ha : R ≤ a := le_max_left _ _
  have hb : R ≤ b := le_max_left _ _
  have pa := h.trans_le ha
  have pb := h.trans_le hb
  have hdiff : a-b ≤ N (x-y) := by
    have hi : N y ≤ b := le_max_right _ _
    apply sub_le_iff_le_add.mpr
    exact max_le (by linarith [N.nonneg (x-y)]) (by linarith [N.triangle x y])
  have hs : N (x - a • N.clip R y) ≤ 2 * N (x-y) := by
    rw [show x - a • N.clip R y = (x-y) + (b-a) • N.clip R y by
      have e : b • N.clip R y = y := smul_inv_smul₀ pb.ne' y
      rw [sub_smul, e]; abel]
    apply (N.add _ _).trans
    rw [N.smul, abs_of_nonpos (sub_nonpos.mpr ho)]
    have hm := mul_le_mul_of_nonneg_left (N.clip_le h y) (sub_nonneg.mpr ho)
    change (a-b) * N (N.clip R y) ≤ (a-b) * 1 at hm
    change N (x-y) + -(b-a) * N (N.clip R y) ≤ _
    linarith
  have ht : a*N (N.clip R x - N.clip R y) ≤ 2 * N (x-y) := by
    rw [← abs_of_pos pa, ← N.smul, smul_sub,
      show a • N.clip R x = x from smul_inv_smul₀ pa.ne' x]
    exact hs
  rw [div_mul_eq_mul_div, le_div_iff₀ h, mul_comm]
  exact (mul_le_mul_of_nonneg_right ha (N.nonneg _)).trans ht

theorem clip_lip (h : 0 < R) (x y : Vec d) :
    N (N.clip R x - N.clip R y) ≤ 2/R * N (x-y) := by
  rcases le_total (max R (N y)) (max R (N x)) with ho|ho
  · exact N.clip_ordered h x y ho
  · rw [N.rev, N.rev x]
    exact N.clip_ordered h y x ho

theorem bounded (h : 0 < R) (x : Vec d) : ‖N.G R x‖^2 ≤ 8/3 :=
  (N.energy _ _).2.trans (by linarith [N.clip_le h x])

theorem long (h : 0 < R) {x : Vec d} (hx : R ≤ N x) :
    1/2 ≤ ‖N.G R x‖^2 := by
  apply N.endpoint
  rw [N.clip_norm h, max_eq_right hx, div_self (h.trans_le hx).ne']

theorem modulus (h : 0 < R) (x y : Vec d) :
    ‖N.G R x - N.G R y‖^2 ≤ 4*levels d/R * N (x-y) := by
  refine (N.F_stability _ _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (N.clip_lip h x y) (by positivity : (0:ℝ) ≤ 2*levels d)).trans ?_
  exact le_of_eq (by ring)

@[simp] theorem G_neg (R : ℝ) (x : Vec d) : N.G R (-x) = -N.G R x := by
  ext i
  simp [G,F,pack,clip]

end John

theorem mean_swap {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    mean (fun x => mean (f x)) = mean (fun y => mean (fun x => f x y)) := by
  unfold mean
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm, div_div, div_div, mul_comm]

theorem cycle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v w : E) :
    ‖u‖^2 + ‖v‖^2 + ‖w‖^2 ≤ ‖u+v‖^2 + ‖v+w‖^2 + ‖w+u‖^2 := by
  have hh := sq_nonneg ‖u+v+w‖
  simp only [norm_add_sq_real, inner_add_left] at hh ⊢
  rw [real_inner_comm u w]
  linarith

variable {I : Type*} [Fintype I]

def triple (f : I → I → I → ℝ) :=
  mean (fun x => mean (fun y => mean (f x y)))

theorem rotate (f : I → I → I → ℝ) :
    triple (fun x y z => f y z x) = triple f := by
  unfold triple
  rw [mean_swap (fun x y => mean (fun z => f y z x))]
  exact mean_congr fun y => mean_swap (fun x z => f y z x)

theorem triple_sum (f g : I → I → I → ℝ) :
    triple (fun x y z => f x y z + g x y z) = triple f + triple g := by
  simp only [triple, mean_add]

variable [Nonempty I]
theorem anchor {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : I → I → E) (odd : ∀ x y, f y x = -f x y) :
    mean (fun x => mean (fun y => ‖f x y‖^2)) ≤
      triple (fun x y z => ‖f x z - f y z‖^2) := by
  let a (x y _ : I) := ‖f x y‖^2
  let g (x y z : I) := ‖f x z - f y z‖^2
  have hc : triple (fun x y z => a x y z + a y z x + a z x y) ≤
      triple (fun x y z => g x y z + g y z x + g z x y) := by
    apply mean_mono; intro x; apply mean_mono; intro y; apply mean_mono; intro z
    have ht := cycle (f x z) (f z y) (f y x)
    have h1 : ‖f x z‖^2 = a z x y := by rw [odd z x, norm_neg]
    have h2 : ‖f z y‖^2 = a y z x := by rw [odd y z,norm_neg]
    have h3 : ‖f y x‖^2 = a x y z := by rw [odd x y,norm_neg]
    have h4 : ‖f x z + f z y‖^2 = g x y z := by rw [odd y z, ← sub_eq_add_neg]
    have h5 : ‖f z y + f y x‖^2 = g z x y := by rw [odd x y, ← sub_eq_add_neg]
    have h6 : ‖f y x + f x z‖^2 = g y z x := by rw [odd z x, ← sub_eq_add_neg]
    linarith
  have rot (u : I → I → I → ℝ) : triple (fun x y z => u z x y) = triple u :=
    (rotate (fun x y z => u y z x)).trans (rotate u)
  rw [triple_sum,triple_sum,triple_sum,triple_sum,rotate a,rot a,rotate g,rot g] at hc
  have : triple a ≤ triple g := by linarith
  simpa [a,g,triple] using! this

/-- (2.3) for an arbitrary indexed empirical distribution. -/
theorem John.average (N : John d) {R : ℝ} (h : 0 < R) (P : I → Vec d) :
    1/2 * mean (fun x => probability (fun y => R ≤ N (P x-P y))) ≤
      triple (fun x y z => ‖N.G R (P x-P z) - N.G R (P y-P z)‖^2) := by
  apply le_trans _ (anchor (fun x y => N.G R (P x-P y))
    (fun x y => by rw [← N.G_neg, neg_sub]))
  rw [← mean_mul]
  refine mean_mono (fun x => ?_)
  unfold probability
  rw [← mean_mul]
  apply mean_mono
  intro y
  split
  · rename_i hx; rw [mul_one]; exact N.long h hx
  · rw [mul_zero]; exact sq_nonneg _

end
end NormANN
