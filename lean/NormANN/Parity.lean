import NormANN.Evaluate
namespace NormANN
open FiniteProbability
noncomputable section
namespace Cut

variable {I Ω : Type*} [Fintype I] [Fintype Ω] [DecidableEq I]

theorem product_law (f : I → Ω → ℝ) :
    mean (fun ω : I → Ω => ∏ i, f i (ω i)) = ∏ i, mean (f i) := by
  unfold mean
  rw [Finset.prod_div_distrib,Fintype.prod_sum (κ := fun _ => Ω) f,
    Finset.prod_const,Finset.card_univ,Fintype.card_fun,Nat.cast_pow]

theorem correlation [Nonempty Ω] (f g : Ω → ℝ)
    (hf : ∀ x, |f x| = 1) (hg : ∀ x, |g x| = 1) :
    mean (fun x => f x * g x) = 1 - 2*probability (fun x => f x ≠ g x) := by
  calc
    _ = mean (fun x => if f x ≠ g x then (-1:ℝ) else 1) := by
      apply mean_congr; intro x
      rcases eq_or_eq_neg_of_abs_eq (hf x) with h|h <;>
        rcases eq_or_eq_neg_of_abs_eq (hg x) with k|k <;> norm_num [h,k]
    _ = _ := by rw [mean_ite (fun x => f x ≠ g x)]; ring

def parity (f : I → Ω → ℝ) (ω : I → Ω) : ℝ := ∏ i, f i (ω i)

omit [DecidableEq I] [Fintype Ω] in
theorem parity_abs {f : I → Ω → ℝ} (hf : ∀ i x, |f i x| = 1) (ω : I → Ω) :
    |parity f ω| = 1 := by
  simp [parity,Finset.abs_prod,hf]

omit [Fintype I] in
theorem recurrence (p : I → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (s : Finset I) :
    let t := ∑ i ∈ s, p i
    let q := (1-∏ i ∈ s, (1-2*p i))/2
    0 ≤ q ∧ q ≤ 1 ∧ t*(1-t) ≤ q ∧ q ≤ t := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    let q := (1-∏ j ∈ s, (1-2*p j))/2
    let t := ∑ j ∈ s, p j
    have he : (1 - (1-2*p i)*(∏ j ∈ s, (1-2*p j)))/2 =
        p i*(1-q)+(1-p i)*q := by unfold q; ring
    dsimp only
    rw [he]
    change 0 ≤ q ∧ q ≤ 1 ∧ t*(1-t) ≤ q ∧ q ≤ t at ih
    obtain ⟨a,b,c,d⟩ := ih
    obtain ⟨e,f⟩ := hp i
    change _ ∧ _ ∧ (p i+t)*(1-(p i+t)) ≤ _ ∧ _ ≤ p i + t
    refine ⟨add_nonneg (mul_nonneg e (sub_nonneg.mpr b))
      (mul_nonneg (sub_nonneg.mpr f) a),?_,?_,?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr f) (sub_nonneg.mpr b)]
    · nlinarith [mul_le_mul_of_nonneg_left d e, sq_nonneg (p i)]
    · nlinarith

theorem parity_bound [Nonempty Ω] {f g : I → Ω → ℝ}
    (hf : ∀ i x, |f i x| = 1) (hg : ∀ i x, |g i x| = 1) :
    let t := ∑ i, probability (fun x => f i x ≠ g i x)
    let q := probability (fun ω => parity f ω ≠ parity g ω)
    t*(1-t) ≤ q ∧ q ≤ t := by
  have he := correlation (parity f) (parity g) (parity_abs hf) (parity_abs hg)
  have he' : mean (fun ω : I → Ω => parity f ω * parity g ω) =
      ∏ i, (1-2*probability (fun x => f i x ≠ g i x)) := by
    simp only [parity,← Finset.prod_mul_distrib]
    rw [product_law (fun i x => f i x * g i x)]
    exact Finset.prod_congr rfl fun i _ => correlation _ _ (hf i) (hg i)
  rw [he'] at he
  have h := (recurrence (fun i => probability (fun x => f i x ≠ g i x))
    (fun _ => ⟨probability_nonneg _,probability_le_one _⟩) Finset.univ).2.2
  rw [he] at h
  dsimp only
  exact ⟨by linarith,by linarith⟩

end Cut
end
end NormANN
