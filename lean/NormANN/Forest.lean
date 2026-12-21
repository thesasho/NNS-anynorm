import NormANN.Survival
namespace NormANN
open FiniteProbability
noncomputable section
set_option synthInstance.maxSize 2048

def repeatUnits (n k : ℕ) := 2^((Nat.clog 2 n + k-1) / k)
def copies (n k : ℕ) := repeatUnits n k * 7

theorem units (n : ℕ) (hk : 1 ≤ k) : n ≤ (repeatUnits n k)^k := by
  let l := Nat.clog 2 n
  have h := Nat.mod_lt (l+k-1) hk
  have he := Nat.div_add_mod (l+k-1) k
  unfold repeatUnits
  rw [← pow_mul,Nat.mul_comm _ k]
  exact (Nat.le_pow_clog (by decide : 1 < 2) n).trans
    (Nat.pow_le_pow_right (by decide) (show l ≤ k*((l+k-1)/k) by omega))

namespace Setup
variable (S : Setup d)
abbrev Randomness (n : ℕ) := Fin (copies n S.k) → S.Tape n (height n)
abbrev Index (n : ℕ) := Fin (copies n S.k) → S.Tree n
def build (P : Fin n → Tuple d) (u : S.Randomness n) : S.Index n :=
  fun i => S.grow P (height n) Finset.univ (u i)
def query (P : Fin n → Tuple d) (q : Tuple d) (idx : S.Index n) :=
  firstSome (S.search P q) _ idx

variable {S} {N : John d}
theorem Valid.forest_sound (h : S.Valid N) (P : Fin n → Tuple d) (q : Tuple d)
    (idx : S.Index n) (i : Fin n) (ok : S.query P q idx = some i) :
    N (S.point q-S.point (P i)) ≤ 5*S.R := by
  obtain ⟨j,hj⟩ := firstSome_witness _ _ _ _ ok
  exact h.search_sound P q _ _ hj

theorem Valid.single_tree (h : S.Valid N) (P : Fin n → Tuple d) (q : Tuple d)
    (i : Fin n) (hn : N (S.point q - S.point (P i)) ≤ 1) :
    (n:ℝ)^(-1/(S.k:ℝ)) ≤ probability
      (fun u => (S.search P q (S.grow P (height n) Finset.univ u)).isSome) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast Fin.pos i
  have hk := h.hk
  apply h.tree_success P q i hn _ _ (Finset.mem_univ _) (by simpa using! enough n) (by positivity)
  rw [Finset.card_univ,Fintype.card_fin,← Real.rpow_mul_natCast hp.le,
      div_mul_cancel₀ _ (by positivity : (S.k:ℝ) ≠ 0),Real.rpow_neg_one,mul_inv_cancel₀ hp.ne']

theorem Valid.complete (h : S.Valid N) (P : Fin n → Tuple d) (q : Tuple d)
    (i : Fin n) (hn : N (S.point q - S.point (P i)) ≤ 1) :
    99/100 ≤ probability (fun u => (S.query P q (S.build P u)).isSome) := by
  let run := fun u => S.search P q (S.grow P (height n) Finset.univ u)
  let E := fun u => (run u).isSome = true
  let U := repeatUnits n S.k
  have hu : 0 < (U:ℝ) := by unfold U repeatUnits; positivity
  have hg : 1/(U:ℝ) ≤ probability E := by
    apply h.tree_success P q i hn _ _ (Finset.mem_univ _) (by simpa using! enough n) (by positivity)
    rw [Finset.card_univ,Fintype.card_fin,div_pow,one_pow,← mul_div_assoc,mul_one,
      div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast units n h.hk
  have hw := forest_bound (U := U) (probability_nonneg E) (probability_le_one E)
    (by rw [mul_comm]; exact (div_le_iff₀ hu).mp hg)
  have he : (fun u => ¬ (S.query P q (S.build P u)).isSome = true) =
      (fun u : S.Randomness n => ∀ j, ¬ E (u j)) := by
    funext u
    simp [query,build,E,run]
  have hf := probability_compl (fun u => (S.query P q (S.build P u)).isSome = true)
  rw [he,probability_all (fun x => ¬ E x),probability_compl] at hf
  change (1-probability E)^(U*7) = _ at hf
  linarith

theorem build_size (S : Setup d) (P : Fin n → Tuple d) (u : S.Randomness n) :
    (∑ i, (S.build P u i).count) ≤ copies n S.k*(2*n-1) ∧
    (∀ i, (S.build P u i).depth ≤ height n) ∧
    (∑ i, ∑ j ∈ Finset.range (height n), (S.build P u i).volume j) ≤
      copies n S.k*(height n*n) := by
  have h (i : Fin (copies n S.k)) :=
    S.tree_size P (height n) Finset.univ (u i) (by simpa using! enough n)
  refine ⟨?_,fun i => (h i).2.1,?_⟩
  · simpa [build] using! Finset.sum_le_card_nsmul Finset.univ _ _ (fun i _ => (h i).1)
  · simpa [build] using! Finset.sum_le_card_nsmul Finset.univ _ _ (fun i _ => S.total_volume P (u i))

end Setup
end
end NormANN
