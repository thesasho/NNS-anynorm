import GeneralNormANN.Tree
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace GeneralNormANN

open scoped ENNReal

/-- Independent preprocessing runs. Querying the resulting list uses no fresh coins. -/
noncomputable def independent {T : Type*} (p : PMF T) : ℕ → PMF (List T)
  | 0 => PMF.pure []
  | k+1 => p.bind fun t => (independent p k).bind fun ts => PMF.pure (t :: ts)

def firstAnswer {T I : Type*} (query : T → Option I) : List T → Option I
  | [] => none
  | t :: ts => match query t with
    | some i => some i
    | none => firstAnswer query ts

theorem forest_failure {T I : Type*} (p : PMF T) (query : T → Option I) (k : ℕ) :
    observe (independent p k) (fun ts => (firstAnswer query ts).isSome) false =
    (observe p (fun t => (query t).isSome) false)^k := by
  induction k with
  | zero => simp [independent, observe, firstAnswer, PMF.pure_apply]
  | succ k ih =>
    simp only [independent, observe, PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_apply, pow_succ', PMF.bind_apply, ← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro t
    cases ht : query t with
    | none =>
      simpa [firstAnswer, ht, PMF.pure_apply, observe] using congrArg (p t * ·) ih
    | some i => simp [firstAnswer, ht, PMF.pure_apply]

theorem bool_total (p : PMF Bool) : (p true).toReal + (p false).toReal = 1 := by
  have ht := p.tsum_coe
  rw [tsum_fintype, Fintype.sum_bool] at ht
  rw [← ENNReal.toReal_add (p.apply_lt_top _).ne (p.apply_lt_top _).ne, ht, ENNReal.toReal_one]

theorem forest_two_thirds {T I : Type*} (p : PMF T) (query : T → Option I) (k : ℕ)
    (h : 2 ≤ k * (observe p (fun t => (query t).isSome) true).toReal) :
    2/3 ≤ (observe (independent p k) (fun ts => (firstAnswer query ts).isSome) true).toReal := by
  let one := observe p (fun t => (query t).isSome)
  let many := observe (independent p k) (fun ts => (firstAnswer query ts).isSome)
  have hf : (many false).toReal = (one false).toReal^k := by
    rw [← ENNReal.toReal_pow, ← forest_failure]
  have ht := bool_total one
  have hs := bool_total many
  change 2 ≤ k * (one true).toReal at h
  change 2/3 ≤ (many true).toReal
  have single : (one false).toReal ≤ Real.exp (-(one true).toReal) := by
    linarith [Real.add_one_le_exp (-(one true).toReal)]
  have bound := pow_le_pow_left₀ ENNReal.toReal_nonneg single k
  rw [← Real.exp_nat_mul] at bound
  have ex : Real.exp ((k : ℝ) * -(one true).toReal) ≤ Real.exp (-2) :=
    Real.exp_le_exp.mpr (by linarith)
  have small : Real.exp (-2) ≤ 1/3 := by
    rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp 2]
  linarith

theorem independent_members {T : Type*} (p : PMF T) (k : ℕ) (ts : List T)
    (h : ts ∈ (independent p k).support) :
    ts.length = k ∧ ∀ t ∈ ts, t ∈ p.support := by
  induction k generalizing ts with
  | zero =>
    have eq : ts = [] := (PMF.mem_support_pure_iff _ _).mp h
    simp [eq]
  | succ k ih =>
    simp only [independent, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
    obtain ⟨t, ht, rest, hr, rfl⟩ := h
    have hrec := ih rest hr
    refine ⟨by simp [hrec.1], fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ht
    · exact hrec.2 _ hu

theorem firstAnswer_sound {T I : Type*} (query : T → Option I) (ts : List T) (valid : I → Prop)
    (h : ∀ t ∈ ts, ∀ i, query t = some i → valid i) (i : I)
    (hi : firstAnswer query ts = some i) : valid i := by
  induction ts with
  | nil => simp [firstAnswer] at hi
  | cons t ts ih =>
    cases ht : query t with
    | none => exact ih (fun u hu => h u (List.mem_cons_of_mem _ hu)) (by simpa [firstAnswer, ht] using hi)
    | some j =>
      have eq : j = i := by simpa [firstAnswer, ht] using hi
      exact eq ▸ h t (by simp) j ht

end GeneralNormANN
