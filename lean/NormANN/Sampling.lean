import NormANN.Balance
import CappedTrials

namespace NormANN
open FiniteProbability
noncomputable section

def low (j : ℕ) (x : Fin (2^w)) : Fin (2^j) := ⟨x.val % 2^j,Nat.mod_lt _ (by positivity)⟩

theorem uniform_low (h : j ≤ w) (f : Fin (2^j) → ℝ) :
    mean (fun x : Fin (2^w) => f (low j x)) = mean f := by
  have eq : 2^(w-j)*2^j = (2:ℕ)^w := by rw [← pow_add,Nat.sub_add_cancel h]
  let e := (finProdFinEquiv (m := 2^(w-j)) (n := 2^j)).trans (finCongr eq)
  have he (x : Fin (2^(w-j))) (y : Fin (2^j)) : low j (e (x,y)) = y := by
    apply Fin.ext
    change (finProdFinEquiv (x,y)).val % 2^j = y.val
    rw [finProdFinEquiv_apply_val,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt y.isLt]
  rw [← mean_equiv e,mean_prod]
  simp only [he, mean_const]

def padded (f : Fin s → ℝ) (i : Fin m) := if h : i.val < s then f ⟨i.val,h⟩ else 0

theorem padded_sum (h : s ≤ m) (f : Fin s → ℝ) :
    ∑ i : Fin m, padded f i = ∑ i, f i := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Fin.sum_univ_add]
  simp [padded]

def validity (s : ℕ) : ℝ := (s:ℝ)/2^(Nat.clog 2 s)

theorem validity_half (hs : 0 < s) : 1/2 ≤ validity s := by
  unfold validity
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  norm_num
  have ht : 2^Nat.clog 2 s ≤ s*2 := by
    by_cases h : s = 1
    · simp [h]
    · have h2 : 1 < s := by omega
      have hp := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h2
      have he := Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide : 1 < 2) h2)
      rw [← he,pow_succ]; omega
  exact_mod_cast ht

abbrev Group (n : ℕ) := Finset (Fin n)
abbrev Selector (n : ℕ) := Fin (2^Nat.clog 2 n)
def pick (X : Group n) (x : Selector n) : Option X :=
  let a := low (Nat.clog 2 X.card) x
  if h : a.val < X.card then some (X.orderIsoOfFin rfl ⟨a.val,h⟩) else none

theorem pick_mean (X : Group n) (hx : X.Nonempty) (f : X → ℝ) :
    mean (fun x => (pick X x).elim 0 f) = validity X.card * mean f := by
  let g := fun i => f (X.orderIsoOfFin rfl i)
  have h : (fun x => (pick X x).elim 0 f) =
      (fun x : Selector n => padded g (low (Nat.clog 2 X.card) x)) := by
    funext x
    unfold pick padded
    dsimp only
    split <;> rfl
  have hc : X.card ≤ n := by simpa using! Finset.card_le_univ X
  rw [h,uniform_low (Nat.clog_mono_right 2 hc),mean,padded_sum (Nat.le_pow_clog (by decide) _),
    Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,← mean_equiv (X.orderIsoOfFin rfl).toEquiv f]
  change _ = validity X.card * mean g
  rw [mean,Fintype.card_fin,validity]
  have hp : 0 < (X.card:ℝ) := by exact_mod_cast hx.card_pos
  field_simp

theorem pick_law {Ω : Type*} [Fintype Ω] (X : Group n) (hx : X.Nonempty)
    (E : Option X → Ω → Prop) (empty : ∀ ω, ¬ E none ω) :
    probability (fun w : Selector n × Ω => E (pick X w.1) w.2) =
      validity X.card * probability (fun w : X × Ω => E (some w.1) w.2) := by
  rw [probability_prod,probability_prod,← pick_mean X hx]
  apply mean_congr; intro x
  cases he : pick X x <;> simp [he,empty]

end
end NormANN
