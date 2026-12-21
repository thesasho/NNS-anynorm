import NormANN.Midpoint
namespace NormANN.Cut
open FiniteProbability
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {M : ℕ} [NeZero M]

def sign (M : ℕ) (x : E I) (i : I) : Fin M → ℝ := mark (rank M (x i))
def bit (M : ℕ) (x : E I) := parity (sign M x)
def mass (M : ℕ) (x y : E I) :=
  ∑ i, probability (fun j => sign M x i j ≠ sign M y i j)

omit [DecidableEq I] in
theorem mass_bound {x y : E I} (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) :
    |mass M x y - sigma x y| ≤ (Fintype.card I:ℝ)/M := by
  have h (i : I) : |x i| ≤ 2 := by rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le x i).trans hx
  have h' (i : I) : |y i| ≤ 2 := by rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le y i).trans hy
  unfold mass sign sigma
  rw [Finset.sum_div,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa [mul_one_div] using! (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => coord (M := M) (h i) (h' i)))

theorem bound {a b x y : E I} (ha : ‖a‖ ≤ 2) (hb : ‖b‖ ≤ 2)
    (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) (hm : (Fintype.card I:ℝ)/M ≤ 1/2) :
    let err := (Fintype.card I:ℝ)/M + (1/4)*(‖x-a‖+‖y-b‖)
    let q := probability (fun r => bit M x r ≠ bit M y r)
    ‖a-b‖^2/64 ≤ q + err ∧ q ≤ ‖a-b‖/4 + err := by
  let s := mass M x y
  let t := sigma a b
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => probability_nonneg _
  have ht : 0 ≤ t := by unfold t sigma; positivity
  have ht' : t ≤ 1/2 := half ha hb
  have hg : |s-sigma x y| ≤ _ := mass_bound (M := M) hx hy
  have hs' : s ≤ 1 := by linarith [(abs_le.mp hg).2,half hx hy]
  have he := robust ha hb hx hy
  have ha' := abs_le.mp (abs_sub_le s (sigma x y) t |>.trans (add_le_add hg he))
  have hb' := parity_bound (f := sign M x) (g := sign M y)
    (fun _ _ => mark_abs _ _) (fun _ _ => mark_abs _ _)
  let q := probability (fun r => bit M x r ≠ bit M y r)
  change s*(1-s) ≤ q ∧ q ≤ s at hb'
  have hl : ‖a-b‖^2/32 ≤ t := lower a b
  have hu : t ≤ ‖a-b‖/4 := upper ha hb
  dsimp only
  change _ ≤ q + _ ∧ q ≤ _
  have he' : t*(1-t) ≤ s*(1-s) + |s-t| := by
    have h1 : |1-(s+t)| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (t-s))
    rw [← abs_mul,mul_one,abs_sub_comm t s] at h2
    linarith [(le_abs_self _).trans h2]
  constructor
  · nlinarith [abs_le.mpr ha']
  · linarith [ha'.2]

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

theorem one_bit {a b : E I} {x y : Ω → E I} {τ : ℝ}
    (ha : ‖a‖ ≤ 2) (hb : ‖b‖ ≤ 2) (hx : ∀ ω, ‖x ω‖ ≤ 2) (hy : ∀ ω, ‖y ω‖ ≤ 2)
    (ax : mean (fun ω => ‖x ω-a‖) ≤ τ/2) (ay : mean (fun ω => ‖y ω-b‖) ≤ τ/2)
    (hm : (Fintype.card I:ℝ)/M ≤ τ/4) (ht : τ ≤ 1) :
    let q := probability (fun r : Ω × (I → Fin M) => bit M (x r.1) r.2 ≠ bit M (y r.1) r.2)
    ‖a-b‖^2/64 ≤ q + τ/2 ∧ q ≤ ‖a-b‖/4 + τ/2 := by
  let f (ω : Ω) := probability (fun r => bit M (x ω) r ≠ bit M (y ω) r)
  let err (ω : Ω) := (Fintype.card I:ℝ)/M + (1/4)*(‖x ω-a‖+‖y ω-b‖)
  have he : mean err ≤ τ/2 := by
    unfold err
    rw [mean_add,mean_const,mean_mul,mean_add]; linarith
  have h (ω : Ω) : ‖a-b‖^2/64 ≤ f ω + err ω ∧ f ω ≤ ‖a-b‖/4 + err ω :=
    bound ha hb (hx ω) (hy ω) (by linarith)
  have h1 := mean_mono (fun ω => (h ω).1)
  have h2 := mean_mono (fun ω => (h ω).2)
  rw [mean_const,mean_add] at h1
  rw [mean_add,mean_const] at h2
  dsimp only
  rw [probability_prod]
  change _ ≤ mean f + _ ∧ mean f ≤ _
  constructor <;> linarith

end
end NormANN.Cut
