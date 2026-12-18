import NormANN.Spec
namespace NormANN
open WordRam

theorem box_euclidean {x : Vec d} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, |x i| ≤ r) : ‖x‖ ≤ Real.sqrt d * r := by
  have hsq : ‖x‖^2 ≤ (Real.sqrt d * r)^2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
    simpa using (Finset.sum_le_card_nsmul Finset.univ (fun i => ‖x i‖ ^ 2) (r^2)
      (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact h i) 2))
  exact le_of_sq_le_sq hsq (by positivity)

noncomputable def cube (d : ℕ) : John d where
  val x := ‖x.ofLp‖
  upper x := (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr (PiLp.norm_apply_le x)
  lower x := box_euclidean (norm_nonneg _) (fun i => by
    rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x.ofLp i)
  nonneg _ := norm_nonneg _
  add x y := norm_add_le x.ofLp y.ofLp
  smul a x := by rw [WithLp.ofLp_smul, norm_smul, Real.norm_eq_abs]

def maxAbs (t : Tuple d) : ℕ := Finset.univ.sup (fun i => (t i).natAbs)

theorem maxAbs_eq (z : Tuple d) : (maxAbs z : ℝ) = ‖(vec z).ofLp‖ := by
  have hn (i : Fin d) : ((z i).natAbs : ℝ) = ‖(vec z).ofLp i‖ := by
    simp [vec, Real.norm_eq_abs]
  apply le_antisymm
  · have h : maxAbs z ≤ ⌊‖(vec z).ofLp‖⌋₊ :=
      Finset.sup_le fun i _ => Nat.le_floor ((hn i).le.trans (norm_le_pi_norm _ i))
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le (norm_nonneg _))
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [← hn]
    exact Nat.cast_le.mpr (Finset.le_sup (f := fun j => (z j).natAbs) (Finset.mem_univ i))

theorem maxAbs_accurate (b d : ℕ) : Accurate (cube d) b (fun z => maxAbs z) := by
  intro t _
  simp [cube, maxAbs_eq]

theorem oracle_exists (N : John d) (b : ℕ) : ∃ a, Accurate N b a := by
  refine ⟨fun t => ⌊N (vec t)⌋, fun t _ => ?_⟩
  have h := Int.floor_le (N (vec t))
  have h' := Int.lt_floor_add_one (N (vec t))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

example : encoded 10 (-(2^20)) 0 = 1 ∧ encoded 10 (-(2^20)) 3 = 1 ∧
    encoded 10 (2^20) 1 = 0 ∧ encoded 10 (2^20) 2 = 0 := by decide

example : InBox 4 ![-16, (0:ℤ), 16] := by
  intro i; fin_cases i <;> norm_num

example (P : Fin 2 → Tuple 1) (eq : P 1 = P 0) (B : ℕ) (N : John 1) :
    ∀ i, N (decode B (P 0) - decode B (P i)) ≤ 1 := by
  intro i
  apply (N.upper _).trans
  fin_cases i <;> simp [eq]

end NormANN
