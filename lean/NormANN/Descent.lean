import NormANN.Objective
import NormANN.Finite

namespace NormANN
noncomputable section
namespace Descent
open FiniteProbability

def project (x : Vec d) : Vec d :=
  WithLp.toLp 2 fun i => max (-2) (min 2 (x i))

theorem inside (x : Vec d) : Box 2 (project x) := by
  intro i
  simp only [project,PiLp.toLp_apply, abs_le]
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem distance (x y : Vec d) (hy : Box 2 y) : ‖project x - y‖^2 ≤ ‖x-y‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  apply pow_le_pow_left₀ (norm_nonneg _)
  obtain ⟨ha,hb⟩ := abs_le.mp (hy i)
  simp only [PiLp.sub_apply,project,PiLp.toLp_apply,Real.norm_eq_abs]
  rcases le_total (x i) (-2) with h|h
  · rw [min_eq_right (by linarith : x i ≤ 2),max_eq_left h,
      abs_of_nonpos (by linarith : -2 - y i ≤ 0),abs_of_nonpos (by linarith : x i-y i ≤ 0)]
    linarith
  rw [max_eq_right (le_min (by norm_num) h)]
  rcases le_total 2 (x i) with h'|h'
  · rw [min_eq_left h',abs_of_nonneg (by linarith : 0 ≤ 2-y i),
      abs_of_nonneg (by linarith : 0 ≤ x i-y i)]
    linarith
  rw [min_eq_right h']

def Good (J : Vec d → ℝ) (x g : Vec d) (M e : ℝ) :=
  ‖g‖ ≤ M ∧ ∀ y, Box 2 y → J x + inner ℝ g (y-x) - e/3 ≤ J y

theorem descent {J : Vec d → ℝ} {x y g : Vec d} {M e t : ℝ} (hy : Box 2 y)
    (ht : 0 < t) (he : 0 < e) (hm : t*M^2 ≤ e/2) (hg : Good J x g M e) :
    2*t*(J x-J y-2*e/3) ≤ ‖x-y‖^2 - ‖project (x-t • g)-y‖^2 := by
  have ha := hg.2 y hy
  rw [← neg_sub x y, inner_neg_right,real_inner_comm] at ha
  have hb := distance (x-t • g) y hy
  rw [show x-t • g-y = x-y-t • g by abel, norm_sub_sq_real (x-y) (t • g), real_inner_smul_right,
      norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_pow] at hb
  have hM := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hg.1 2) ht.le
  linarith [mul_le_mul_of_nonneg_left ha ht.le,
    mul_le_mul_of_nonneg_left (hM.trans hm) ht.le, mul_pos ht he]

/-- A step is allowed to fail. On success, return the new iterate. -/
def sumRun (step : Vec d → Ω → Option (Vec d)) :
    (n : ℕ) → Vec d → (Fin n → Ω) → Option (Vec d)
  | 0, _, _ => some 0
  | n+1, x, ω => (step x (ω 0)).bind fun z =>
      (sumRun step n z (fun i => ω i.succ)).map (x + ·)

theorem failure [Fintype Ω] [Nonempty Ω] {r : ℝ} (hr : 0 ≤ r)
    (step : Vec d → Ω → Option (Vec d))
    (safe : ∀ x ω y, Box 2 x → step x ω = some y → Box 2 y)
    (fail : ∀ x, Box 2 x → probability (fun o => step x o = none) ≤ r)
    (n : ℕ) (x : Vec d) (hx : Box 2 x) :
    probability (fun ω => sumRun step n x ω = none) ≤ (n:ℝ)*r := by
  classical
  induction n generalizing x with
  | zero => simp [sumRun]
  | succ n ih =>
    rw [probability_cons]
    have h (o : Ω) :
        probability (fun ω : Fin n → Ω => sumRun step (n+1) x (Fin.cons o ω) = none) ≤
        (if step x o = none then (1:ℝ) else 0) + n*r := by
      cases ho : step x o with
      | none => simp [sumRun,ho]; positivity
      | some z => simpa [sumRun,ho] using ih z (safe x o z hx ho)
    refine (mean_mono h).trans ?_
    rw [mean_add, mean_const,mean_indicator,Nat.cast_succ]
    linarith [fail x hx]

theorem telescope {J : Vec d → ℝ} {y : Vec d} {t e : ℝ} (ht : 0 < t)
    (step : Vec d → Ω → Option (Vec d))
    (valid : ∀ x ω z, Box 2 x → step x ω = some z →
      Box 2 z ∧ 2*t*(J x-J y-2*e/3) ≤ ‖x-y‖^2 - ‖z-y‖^2)
    (n : ℕ) (x : Vec d) (hx : Box 2 x) (ω : Fin n → Ω) (u : Vec d)
    (run : sumRun step n x ω = some u)
    (a : Vec d) (c : ℝ) (hl : ∀ v, c + inner ℝ a v ≤ J v) :
    2*t*((n:ℝ)*(c-J y-2*e/3)+inner ℝ a u) ≤ ‖x-y‖^2 := by
  induction n generalizing x u with
  | zero =>
    simp only [sumRun,Option.some.injEq] at run
    subst u; simp
  | succ n ih =>
    rw [sumRun] at run
    cases h : step x (ω 0) with
    | none => simp [h] at run
    | some z =>
      obtain ⟨hz,hs⟩ := valid x _ z hx h
      rw [h,Option.bind_some,Option.map_eq_some_iff] at run
      obtain ⟨v,hv,rfl⟩ := run
      rw [inner_add_right,Nat.cast_succ]
      linarith [ih z hz _ v hv, mul_le_mul_of_nonneg_left (hl x) ht.le]

theorem finish {N : John d} {v : Vec d} {s t e : ℝ} (hs : 0 ≤ s)
    (hv : N v ≤ 1) (ht : 0 < t)
    (step : Vec d → Ω → Option (Vec d))
    (valid : ∀ x ω z, Box 2 x → step x ω = some z →
      Box 2 z ∧ 2*t*(N.J s v x-N.J s v (N.prox s v)-2*e/3) ≤
        ‖x-N.prox s v‖^2 - ‖z-N.prox s v‖^2)
    (n : ℕ) (hn : 0 < n) (big : 3 ≤ t*n*e)
    (ω : Fin n → Ω) (u : Vec d) (run : sumRun step n 0 ω = some u) :
    ‖(n:ℝ)⁻¹ • u - N.prox s v‖^2 ≤ 2*e := by
  let bar := (n:ℝ)⁻¹ • u
  obtain ⟨a,ha⟩ := N.support v bar hs (le_refl _)
  have hz : Box 2 (0 : Vec d) := by intro i; simp
  have hl (x : Vec d) : N.J s v bar - inner ℝ a bar + inner ℝ a x ≤ N.J s v x := by
    have h := ha.lower x
    rw [inner_sub_right] at h
    linarith
  have he := telescope ht step valid n 0 hz ω u run a _ hl
  have eq : inner ℝ a u = (n:ℝ)*inner ℝ a bar := by
    rw [← real_inner_smul_right,smul_inv_smul₀ (by positivity : (n:ℝ) ≠ 0)]
  have bound := (N.H_upper s v).trans hv
  rw [John.H,John.J] at bound
  rw [zero_sub,norm_neg,eq] at he
  have hg := N.growth s v bar
  rw [norm_sub_rev] at hg
  change ‖bar - _‖^2 ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < t*(n:ℝ) by positivity)
  linarith [mul_le_mul_of_nonneg_left hg (show 0 ≤ t*(n:ℝ) by positivity),
    N.nonneg (v-s • N.prox s v)]

end Descent
end
end NormANN
