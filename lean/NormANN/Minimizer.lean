import NormANN.Spec
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

namespace NormANN.John
noncomputable section

variable (N : John d)

@[simp] theorem zero : N 0 = 0 := by
  simpa using N.smul 0 (0 : Vec d)

@[simp] theorem neg (x : Vec d) : N (-x) = N x := by
  simpa using N.smul (-1) x

theorem rev (x y : Vec d) : N (x-y) = N (y-x) := by
  rw [← N.neg (x-y), neg_sub]

theorem triangle (x y : Vec d) : N x ≤ N (x-y) + N y := by
  simpa using N.add (x-y) y

theorem lipschitz (x y : Vec d) : |N x - N y| ≤ N (x-y) := by
  rw [abs_le]; constructor
  · have h := N.triangle y x; rw [N.rev] at h; linarith
  · linarith [N.triangle x y]

theorem continuous : Continuous N.val := by
  apply (LipschitzWith.of_dist_le_mul (K := 1) _).continuous
  intro x y
  simpa [Real.dist_eq, dist_eq_norm] using (N.lipschitz x y).trans (N.upper _)

def J (s : ℝ) (v u : Vec d) := N (v - s • u) + ‖u‖^2 / 2

theorem J_min (s : ℝ) (v : Vec d) : ∃ x, ∀ y, N.J s v x ≤ N.J s v y := by
  have hn := N.nonneg v
  have hz : (0 : Vec d) ∈ Metric.closedBall 0 (N v + 1) :=
    Metric.mem_closedBall_self (by linarith)
  have hc : Continuous (N.J s v) := by
    unfold J
    apply Continuous.add
    · exact N.continuous.comp (show Continuous (fun u : Vec d => v - s • u) by fun_prop)
    · fun_prop
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall _ _).exists_isMinOn ⟨_,hz⟩ hc.continuousOn
  refine ⟨x,fun y => ?_⟩
  by_cases hy : y ∈ Metric.closedBall 0 (N v + 1)
  · exact hx hy
  apply (hx hz).trans
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hy
  simp only [J, smul_zero, sub_zero, norm_zero]
  nlinarith [N.nonneg (v-s • y),sq_nonneg (‖y‖-1)]

def prox (s : ℝ) (v : Vec d) := (N.J_min s v).choose

theorem minimal (s : ℝ) (v y : Vec d) : N.J s v (N.prox s v) ≤ N.J s v y :=
  (N.J_min s v).choose_spec y

theorem J_mix (s : ℝ) (v x y : Vec d) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    N.J s v ((1-t) • x + t • y) ≤
    (1-t)*N.J s v x + t*N.J s v y - t*(1-t)*‖x-y‖^2/2 := by
  have hn := N.add ((1-t) • (v-s • x)) (t • (v-s • y))
  rw [N.smul, N.smul, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h1)] at hn
  rw [show (1-t) • (v-s • x) + t • (v-s • y) =
    v-s • ((1-t) • x + t • y) by module] at hn
  unfold J
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h1)]
  linear_combination hn

/-- A minimum of the strongly convex objective has quadratic growth. -/
theorem growth (s : ℝ) (v y : Vec d) :
    ‖N.prox s v - y‖^2 / 2 ≤ N.J s v y - N.J s v (N.prox s v) := by
  let x := N.prox s v
  let A := ‖x-y‖^2/2
  let B := N.J s v y - N.J s v x
  have hB : 0 ≤ B := sub_nonneg.mpr (N.minimal s v y)
  change A ≤ B
  by_contra! h
  have hA : 0 < A := by linarith
  let t := (A-B)/(2*A)
  have ht : 0 < t := div_pos (by linarith) (by positivity)
  have hu : t ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2*A)).mpr (by linarith)
  have htA : t*(2*A) = A-B := div_mul_cancel₀ _ (by positivity)
  have hlt : 0 < t*((1-t)*A-B) := mul_pos ht (by linarith)
  have hc := (N.minimal s v _).trans (N.J_mix s v x y ht.le hu)
  change N.J s v x ≤ _ at hc
  dsimp [A,B] at hlt
  linarith

theorem prox_unique (s : ℝ) (v y : Vec d) (h : ∀ u, N.J s v y ≤ N.J s v u) :
    N.prox s v = y := by
  have h0 := N.growth s v y
  have h1 := h (N.prox s v)
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (N.prox s v - y)]))

@[simp] theorem prox_neg (s : ℝ) (v : Vec d) :
    N.prox s (-v) = -N.prox s v := by
  have flip (x : Vec d) : N.J s (-v) x = N.J s v (-x) := by
    simp only [J,smul_neg,norm_neg]
    rw [← N.neg (-v - s • x), show -(-v - s • x) = v - -(s • x) by abel]
  apply N.prox_unique
  intro u
  rw [flip, flip, neg_neg]
  apply N.minimal

theorem J_lip (s : ℝ) (v w u : Vec d) :
    N.J s v u - N.J s w u ≤ N (v-w) := by
  have h := N.triangle (v-s • u) (w-s • u)
  rw [sub_sub_sub_cancel_right] at h
  unfold J; linarith

theorem stability (s : ℝ) (v w : Vec d) :
    ‖N.prox s v - N.prox s w‖^2 ≤ 2*N (v-w) := by
  have h := N.growth s w (N.prox s v)
  rw [norm_sub_rev] at h
  have j := N.J_lip s w v (N.prox s v)
  rw [N.rev] at j
  linarith [N.growth s v (N.prox s w), N.J_lip s v w (N.prox s w)]

end
end NormANN.John
