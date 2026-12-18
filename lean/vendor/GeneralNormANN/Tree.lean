import GeneralNormANN.Problem
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

namespace GeneralNormANN

open scoped ENNReal

/-- Observe a deterministic Boolean event after preprocessing with a discrete law. -/
noncomputable def observe {α : Type*} (p : PMF α) (event : α → Bool) : PMF Bool :=
  p.bind fun a => PMF.pure (event a)

theorem observe_const {α : Type*} (p : PMF α) (b : Bool) :
    observe p (fun _ => b) = PMF.pure b := PMF.bind_const _ _

theorem observe_mass {A : Type*} (p : PMF A) (f : A → Bool) :
    observe p f true = p.toOuterMeasure {a | f a} := by
  classical
  simp only [observe, PMF.bind_apply, PMF.toOuterMeasure_apply]
  apply tsum_congr
  intro a
  cases h : f a <;> simp [h, PMF.pure_apply]

/-- Lower-bound a mixture by keeping just the outcomes of a good event. -/
theorem mixture_lower {α : Type*} (p : PMF α) (branch : α → PMF Bool) (good : α → Bool)
    (b : ℝ≥0∞) (hb : ∀ a, good a = true → b ≤ branch a true) :
    observe p good true * b ≤ p.bind branch true := by
  classical
  rw [observe, PMF.bind_apply, ← ENNReal.tsum_mul_right, PMF.bind_apply]
  apply ENNReal.tsum_le_tsum
  intro a
  cases h : good a
  · simp [PMF.pure_apply]
  · simpa [h, PMF.pure_apply] using mul_le_mul_left' (hb a h) (p a)

inductive Tree (X C : Type*) (n : ℕ)
  | leaf (ids : List (Fin n))
  | ball (center : X) (rep : Fin n) (rest : Tree X C n)
  | cut (code : C) (left right : Tree X C n)

inductive Split (X C : Type*) (n : ℕ)
  | ball (center : X) (rep : Fin n)
  | cut (law : PMF C)

variable {X C : Type*} [PseudoMetricSpace X] {n : ℕ}

noncomputable def outside (P : Dataset X n) (A : List (Fin n)) (z : X) (R : ℝ) :=
  A.filter fun i => decide (R < dist z (P i))

def side (P : Dataset X n) (A : List (Fin n)) (cuts : C → X → Bool) (c : C) (b : Bool) :=
  A.filter fun i => cuts c (P i) == b

/-- `keep` is the close-pair retention probability (one minus the separation bound).
The supplier chooses a ball or a cut law for the *current* data subset. -/
structure Partition (P : Dataset X n) (cuts : C → X → Bool) (R : ℝ) (keep : ℝ≥0∞) (cutDen : ℕ := 50) where
  choose : List (Fin n) → Split X C n
  valid : ∀ (A : List (Fin n)), A.Nodup → 100 < A.length → match choose A with
    | .ball z rep => rep ∈ A ∧ dist z (P rep) ≤ R ∧
        50 * (outside P A z R).length ≤ 49 * A.length
    | .cut law => (∀ c ∈ law.support, ∀ b,
        cutDen * (side P A cuts c b).length ≤ (cutDen-1) * A.length) ∧
        ∀ x y, dist x y ≤ 1 → keep ≤ observe law (fun c => cuts c x == cuts c y) true

noncomputable def Tree.query (P : Dataset X n) (cuts : C → X → Bool) (R : ℝ) (q : X) :
    Tree X C n → Option (Fin n)
  | .leaf ids => (scan (fun i => decide (dist q (P i) ≤ 2*R+1)) ids).1
  | .ball z rep child => if dist q z ≤ R+1 then some rep else child.query P cuts R q
  | .cut c left right => if cuts c q then left.query P cuts R q else right.query P cuts R q

/-- Preprocessing samples both child indexes, independently given the cut. -/
noncomputable def buildTree {P : Dataset X n} {cuts : C → X → Bool} {R keep} {cutDen : ℕ}
    (parts : Partition P cuts R keep cutDen) : ℕ → List (Fin n) → PMF (Tree X C n)
  | 0, A => PMF.pure (.leaf A)
  | h+1, A =>
    if A.length ≤ 100 then PMF.pure (.leaf A)
    else match parts.choose A with
      | .ball z rep => (buildTree parts h (outside P A z R)).bind fun child =>
          PMF.pure (.ball z rep child)
      | .cut law => law.bind fun c =>
          (buildTree parts h (side P A cuts c true)).bind fun left =>
          (buildTree parts h (side P A cuts c false)).bind fun right =>
          PMF.pure (.cut c left right)

private theorem leaf_sound (P : Dataset X n) (cuts : C → X → Bool) (R : ℝ)
    (q : X) (A : List (Fin n)) (i : Fin n)
    (hi : (Tree.leaf A).query P cuts R q = some i) : dist q (P i) ≤ 2*R+1 := by
  rw [Tree.query, (scan_spec _ _).1] at hi
  simpa using List.find?_some hi

theorem tree_sound {P : Dataset X n} {cuts : C → X → Bool} {R keep} {cutDen : ℕ}
    (parts : Partition P cuts R keep cutDen) (h : ℕ) (A : List (Fin n)) (t : Tree X C n)
    (distinct : A.Nodup) (ht : t ∈ (buildTree parts h A).support) (q : X) (i : Fin n)
    (hi : t.query P cuts R q = some i) : dist q (P i) ≤ 2*R+1 := by
  induction h generalizing A t with
  | zero =>
    simp [buildTree] at ht
    exact leaf_sound P cuts R q A i (ht ▸ hi)
  | succ h ih =>
    by_cases small : A.length ≤ 100
    · simp [buildTree, small] at ht
      exact leaf_sound P cuts R q A i (ht ▸ hi)
    have hv := parts.valid A distinct (by omega)
    cases hs : parts.choose A with
    | ball z rep =>
      simp only [hs] at hv
      simp only [buildTree, small, if_false, hs, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at ht
      obtain ⟨child, hc, rfl⟩ := ht
      simp only [Tree.query] at hi
      split at hi
      · cases hi
        linarith [dist_triangle q z (P i), hv.2.1]
      · exact ih _ _ (List.Nodup.filter _ distinct) hc hi
    | cut law =>
      simp only [buildTree, small, if_false, hs, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at ht
      obtain ⟨c, _, l, hl, r, hr, rfl⟩ := ht
      simp only [Tree.query] at hi
      split at hi
      · exact ih _ _ (List.Nodup.filter _ distinct) hl hi
      · exact ih _ _ (List.Nodup.filter _ distinct) hr hi

private theorem leaf_hit (P : Dataset X n) (cuts : C → X → Bool) {R : ℝ} (hR : 0 ≤ R)
    (q : X) (A : List (Fin n)) (i : Fin n) (hi : i ∈ A) (near : dist q (P i) ≤ 1) :
    ((Tree.leaf A).query P cuts R q).isSome = true := by
  rw [Tree.query, (scan_spec _ _).1, List.find?_isSome]
  exact ⟨i, hi, decide_eq_true (by linarith)⟩

private theorem cut_observe (P : Dataset X n) (cuts : C → X → Bool) (R : ℝ) (q : X) (c : C)
    (L M : PMF (Tree X C n)) :
    observe (L.bind fun l => M.bind fun r => PMF.pure (.cut c l r : Tree X C n))
      (fun t => (t.query P cuts R q).isSome) =
    observe (if cuts c q then L else M) (fun t => (t.query P cuts R q).isSome) := by
  cases hs : cuts c q <;> simp [observe, PMF.bind_bind, Tree.query, hs]

/-- Any fixed witness survives h adaptive levels with probability at least keep^h.
The built tree can also answer early with a different valid representative. -/
theorem tree_success {P : Dataset X n} {cuts : C → X → Bool} {R keep} {cutDen : ℕ}
    (parts : Partition P cuts R keep cutDen) (hR : 0 ≤ R) (hk : keep ≤ 1)
    (h : ℕ) (A : List (Fin n)) (q : X) (i : Fin n)
    (distinct : A.Nodup) (hi : i ∈ A) (near : dist q (P i) ≤ 1) :
    keep^h ≤ observe (buildTree parts h A) (fun t => (t.query P cuts R q).isSome) true := by
  induction h generalizing A with
  | zero => simp [buildTree, observe, leaf_hit P cuts hR q A i hi near, PMF.pure_apply]
  | succ h ih =>
    have powbound : keep^(h+1) ≤ 1 := pow_le_one₀ (zero_le _) hk
    by_cases small : A.length ≤ 100
    · simpa [buildTree, small, observe, leaf_hit P cuts hR q A i hi near, PMF.pure_apply]
        using powbound
    have hv := parts.valid A distinct (by omega)
    cases hs : parts.choose A with
    | ball z rep =>
      by_cases close : dist q z ≤ R+1
      · simpa [buildTree, small, hs, observe, PMF.bind_bind, Tree.query, close, PMF.pure_apply]
          using powbound
      · have far : R < dist z (P i) := by
          linarith [dist_triangle q (P i) z, dist_comm (P i) z]
        have sub := ih (outside P A z R) (List.Nodup.filter _ distinct) (by simp [outside, hi, far])
        apply le_trans (pow_le_pow_of_le_one (zero_le _) hk (Nat.le_succ h))
        simpa [buildTree, small, hs, observe, PMF.bind_bind, Tree.query, close] using sub
    | cut law =>
      simp only [hs] at hv
      let branch := fun c => observe (if cuts c q then buildTree parts h (side P A cuts c true)
        else buildTree parts h (side P A cuts c false)) (fun t => (t.query P cuts R q).isSome)
      have retain := hv.2 q (P i) near
      have good : ∀ c, (cuts c q == cuts c (P i)) = true → keep^h ≤ branch c true := by
        intro c eqSide
        have eq := beq_iff_eq.mp eqSide
        cases s : cuts c q <;> simp only [branch, s, Bool.false_eq_true, if_false, if_true] <;>
          apply ih <;> first | exact List.Nodup.filter _ distinct | simp [side, hi, ← eq, s]
      calc
        keep^(h+1) = keep * keep^h := pow_succ' _ _
        _ ≤ observe law (fun c => cuts c q == cuts c (P i)) true * keep^h :=
          mul_le_mul_right' retain _
        _ ≤ law.bind branch true := mixture_lower law branch _ _ good
        _ = _ := by
          simp only [buildTree, small, if_false, hs]
          change _ = ((law.bind _).bind _) true
          rw [PMF.bind_bind]
          congr 1
          apply congrArg (PMF.bind law)
          funext c
          exact (cut_observe P cuts R q c _ _).symm

end GeneralNormANN
