import NormANN.Partition
namespace NormANN
open FiniteProbability
noncomputable section

variable {I Ω : Type*} [Fintype I] [Nonempty I] [Fintype Ω] [Nonempty Ω]

def Balanced (f : I → Bool) := ∀ b : Bool, probability (fun i => f i = b) ≤ 4095/4096

def separated (f : I → Bool) := mean (fun i => probability (fun j => f i ≠ f j))

theorem unbalanced {f : I → Bool} (h : ¬Balanced f) : separated f ≤ 2/4096 := by
  unfold Balanced at h
  push Not at h
  obtain ⟨b,hb⟩ := h
  let p := probability (fun i => f i ≠ b)
  have hp : p = 1 - probability (fun i => f i = b) := probability_compl _
  calc
    separated f ≤ mean (fun i => (if f i ≠ b then 1 else 0) + p) := by
      apply mean_mono
      intro i
      by_cases he : f i = b
      · simp only [he,ne_eq,not_true_eq_false,ite_false,zero_add]
        exact probability_mono fun j h' => Ne.symm h'
      · rw [ite_eq_left he]
        exact (probability_le_one _).trans (le_add_of_nonneg_right (probability_nonneg _))
    _ ≤ _ := by
      rw [mean_add,mean_const,mean_indicator]
      change p+p ≤ _
      linarith

omit [Nonempty I] [Nonempty Ω] in
theorem sep_mean (f : Ω → I → Bool) :
    mean (fun ω => separated (f ω)) =
      mean (fun i => mean (fun j => probability (fun ω => f ω i ≠ f ω j))) := by
  unfold separated
  rw [mean_swap (fun ω i => probability (fun j => f ω i ≠ f ω j))]
  apply mean_congr; intro i
  unfold probability
  exact mean_swap (fun ω j => @ite ℝ (f ω i ≠ f ω j) (Classical.propDecidable _) 1 0)

theorem balance (f : Ω → I → Bool)
    (h : 1/512 ≤ mean (fun ω => separated (f ω))) :
    1/1024 ≤ probability (fun ω => Balanced (f ω)) := by
  classical
  have hu (ω : Ω) : separated (f ω) ≤ if Balanced (f ω) then 1 else 2/4096 := by
    split
    · exact mean_le fun i => probability_le_one _
    · exact unbalanced (by assumption)
  have hm := h.trans (mean_mono hu)
  rw [mean_ite (fun ω => Balanced (f ω))] at hm
  linarith

namespace Setup
variable (S : Setup d)
def Diffuse (N : John d) (P : I → Tuple d) :=
  ∀ i, probability (fun j => N (S.point (P j)-S.point (P i)) ≤ S.R) < 1/2

variable {S} {N : John d}

theorem far {P : I → Tuple d} (hd : S.Diffuse N P) (i : I) :
    1/2 ≤ probability (fun j => (S.R:ℝ) ≤ N (S.point (P i)-S.point (P j))) := by
  have hp := hd i
  refine le_trans ?_ (probability_mono (E := fun j => ¬ N (S.point (P j)-S.point (P i)) ≤ S.R) ?_)
  · rw [probability_compl]; linarith
  · intro j h
    rw [← N.neg,neg_sub]
    exact (lt_of_not_ge h).le

theorem Valid.balance (h : S.Valid N) (P : I → Tuple d) (hd : S.Diffuse N P) :
    1/1024 ≤ probability (fun w : I × S.Coins =>
      Balanced (fun i => S.paint (P w.1) w.2 (P i))) := by
  let f (z : I) (ω : S.Coins) (i : I) := S.paint (P z) ω (P i)
  let a (i z : I) := N.G S.R (S.point (P i) - S.point (P z))
  let g (i j z : I) := ‖a i z - a j z‖^2
  have hr : 0 < (S.R:ℝ) := by exact_mod_cast h.pos
  have hav : 1/4 ≤ triple g := by
    have hlo := mean_mono (fun i => far hd i)
    rw [mean_const] at hlo
    exact le_trans (by linarith) (N.average hr (fun i => S.point (P i)))
  have hx (z i j : I) :
      1/64*g i j z ≤ probability (fun ω => f z ω i ≠ f z ω j) + θ S.k/2 := by
    rw [one_div,mul_comm,← div_eq_mul_inv]
    exact (h.split (P i) (P j) (P z)).1
  have hz (z : I) : 1/64 * mean (fun i => mean (fun j => g i j z)) ≤
      mean (fun ω => separated (f z ω)) + θ S.k/2 := by
    rw [sep_mean]
    have ht := mean_mono (fun i => mean_mono (fun j => hx z i j))
    simp only [mean_add,mean_const,mean_mul] at ht
    exact ht
  have hu := mean_mono hz
  rw [mean_mul,mean_add,mean_const] at hu
  change 1/64 * triple (fun z i j => g i j z) ≤ _ at hu
  rw [rotate g] at hu
  apply NormANN.balance (fun w : I × S.Coins => f w.1 w.2)
  rw [mean_prod]
  dsimp only
  linarith [h.small]
end Setup
end
end NormANN
