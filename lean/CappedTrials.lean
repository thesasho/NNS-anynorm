import Probability.Finite

/-!
Finite retry and amplification lemmas for the proposed word-RAM ANN.
The outcome of a trial is classified relative to a fixed witness and query
for the proof only. The builder only observes whether a rule was accepted.
The trial law is an input here. Instantiating it with the actual randomized
partition and proving the machine consumes independent blocks are separate goals.
-/

namespace NormANN
open FiniteProbability

inductive Trial where
  | retry
  | keep
  | lose
  deriving DecidableEq

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

/-- Exhaustion loses this witness. The first accepted rule ends the search. -/
def lost (trial : Ω → Trial) : (j : ℕ) → (Fin j → Ω) → Prop
  | 0, _ => True
  | j + 1, xs =>
    if trial (xs 0) = .retry then lost trial j (fun i => xs i.succ)
    else trial (xs 0) = .lose

theorem lost_succ (trial : Ω → Trial) (j : ℕ) :
    probability (lost trial (j+1)) =
      probability (fun x => trial x = .lose) +
      (1 - probability (fun x => trial x ≠ .retry)) * probability (lost trial j) := by
  classical
  let p := probability (lost trial j)
  unfold probability at *
  rw [← mean_equiv (Fin.consEquiv (fun _ : Fin (j+1) => Ω)), mean_prod]
  calc
    _ = mean (fun x => (if trial x = .lose then (1 : ℝ) else 0) +
        (if trial x ≠ .retry then 0 else p)) := by
      apply mean_congr
      intro x
      cases h : trial x <;>
        simp [Fin.consEquiv, lost, h, p, probability]
    _ = _ := by
      rw [mean_add, mean_ite (fun x => trial x ≠ .retry)]
      simp [p, probability]
      apply mean_congr
      intro x
      by_cases h : trial x = .lose <;> simp [h]

theorem lost_le (trial : Ω → Trial) {r : ℝ} (hr : 0 ≤ r)
    (hb : probability (fun x => trial x = .lose) ≤
      r * probability (fun x => trial x ≠ .retry)) (j : ℕ) :
    probability (lost trial j) ≤ r + (1 - probability (fun x => trial x ≠ .retry)) ^ j := by
  induction j with
  | zero => rw [pow_zero]; linarith [probability_le_one (lost trial 0)]
  | succ j ih =>
    rw [lost_succ, pow_succ]
    have h := mul_le_mul_of_nonneg_left ih
      (sub_nonneg.mpr (probability_le_one (fun x => trial x ≠ .retry)))
    linarith

/-- A block of m independent trials with m*p ≥ 1 halves failure probability. -/
theorem block_half {p : ℝ} {m : ℕ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (hm : 1 ≤ (m : ℝ) * p) : (1 - p)^m ≤ 1 / 2 := by
  have hp := one_add_mul_le_pow (a := p) (by linarith) m
  have h := pow_le_one₀ (n := m) (a := (1-p)*(1+p))
    (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg p])
  rw [mul_pow] at h
  have ht := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ (1+p)^m by linarith)
    (pow_nonneg (sub_nonneg.mpr h₁) m)
  linarith

def trialCap (k : ℕ) := 4096 * (14 + (k.log2 + 1))

/-- The stronger 3θ/4 estimate in paper.tex leaves room for exhaustion.
The hypothesis uses joint bad-and-accepted mass, with no independence assumption
between accepting a rule and losing the witness. -/
theorem capped_node_loss (trial : Ω → Trial) (k : ℕ) (hk : 0 < k)
    (ha : 1 / 4096 ≤ probability (fun x => trial x ≠ .retry))
    (hb : probability (fun x => trial x = .lose) ≤
      3 / (16384 * (k : ℝ)) * probability (fun x => trial x ≠ .retry)) :
    probability (lost trial (trialCap k)) ≤ 1 / (4096 * (k : ℝ)) := by
  let a := probability (fun x => trial x ≠ .retry)
  have ha₀ : 0 ≤ a := probability_nonneg _
  have ha₁ : a ≤ 1 := probability_le_one _
  have h := block_half (m := 4096) ha₀ ha₁ (by norm_num; unfold a; linarith)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hk₂ : (k : ℝ) < 2 ^ (k.log2 + 1) := by exact_mod_cast Nat.lt_log2_self
  have htail : (1 - a) ^ trialCap k ≤ 1 / (16384 * (k : ℝ)) := by
    rw [trialCap, pow_mul]
    refine (pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr ha₁) _) h _).trans ?_
    rw [div_pow, one_pow, pow_add]
    exact one_div_le_one_div_of_le (by positivity) (by norm_num; linarith only [hk₂])
  have small : 3 / (16384 * (k : ℝ)) + 1 / (16384 * (k : ℝ)) ≤ 1 / (4096 * (k : ℝ)) := by
    field_simp
    norm_num
  exact (lost_le trial (r := 3 / (16384 * (k : ℝ))) (by positivity) hb (trialCap k)).trans
    ((add_le_add le_rfl htail).trans small)

/-- For a tree that succeeds with probability p ≥ 1/U, use seven blocks. -/
theorem forest_bound {p : ℝ} {U : ℕ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (hu : 1 ≤ (U : ℝ) * p) : (1 - p) ^ (U * 7) ≤ 1 / 100 := by
  rw [pow_mul]
  refine (pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr h₁) _)
    (block_half h₀ h₁ hu) 7).trans ?_
  norm_num

end NormANN
