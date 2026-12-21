import NormANN.Node
namespace NormANN
open FiniteProbability
noncomputable section
set_option synthInstance.maxSize 2048

def height (s : ℕ) := 4096 * Nat.clog 2 s + 1
def Enough (s t : ℕ) := (s:ℝ)*(4095/4096:ℝ)^t < 1

theorem enough (s : ℕ) : Enough s (height s) := by
  have h : (4095/4096:ℝ)^4096 ≤ 1/2 := by
    have := block_half (p := 1/4096) (m := 4096) (by norm_num) (by norm_num) (by norm_num)
    rw [show (1:ℝ)-1/4096=4095/4096 by norm_num] at this
    exact this
  let l := Nat.clog 2 s
  have hh : (s:ℝ) ≤ 2^l := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) s
  have ht : (s:ℝ)*((4095/4096:ℝ)^4096)^l ≤ 1 := by
    calc
      _ ≤ (2:ℝ)^l * (1/2:ℝ)^l := by gcongr
      _ = 1 := by rw [← mul_pow]; norm_num
  unfold Enough height
  rw [pow_succ,pow_mul,← mul_assoc]
  change (s:ℝ)*((4095/4096:ℝ)^4096)^l*(4095/4096) < _
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht (by norm_num)) (by norm_num)

namespace Setup
variable (S : Setup d)

inductive Tree (n : ℕ) where
  | fail (size : ℕ)
  | leaf (i : Fin n)
  | fork (size : ℕ) (r : S.Rule n) (sub : Bool → Tree n)

abbrev Tape (n t : ℕ) := Fin t → S.Block n

variable (P : Fin n → Tuple d)

def grow : (t : ℕ) → Group n → S.Tape n t → S.Tree n
  | 0, X, _ => .fail X.card
  | t+1, X, u =>
    if hx : X.Nonempty then
      if X.card ≤ 1 then .leaf (X.min' hx)
      else
        match S.node P X (u 0) with
        | none => .fail X.card
        | some r => .fork X.card r fun b =>
          grow t (S.child P X r b) (fun i => u i.succ)
    else .fail 0

open scoped Classical in
def search (q : Tuple d) : S.Tree n → Option (Fin n)
  | .fail _ => none
  | .leaf i => if S.answers (P i) q then some i else none
  | .fork _ r sub =>
    match S.route P r q with
    | .inl i => some i
    | .inr b => search q (sub b)

variable {S}
def Tree.count : S.Tree n → ℕ
  | .fail s => if s = 0 then 0 else 1
  | .leaf _ => 1
  | .fork _ _ sub => 1+(sub false).count+(sub true).count

def Tree.depth : S.Tree n → ℕ
  | .fail s => if s = 0 then 0 else 1
  | .leaf _ => 1
  | .fork _ _ sub => 1+max (sub false).depth (sub true).depth

def Tree.volume : S.Tree n → ℕ → ℕ
  | .fail s, 0 => s
  | .leaf _, 0 => 1
  | .fork s _ _, 0 => s
  | .fork _ _ sub, j+1 => (sub false).volume j + (sub true).volume j
  | _, _+1 => 0

theorem Valid.search_sound {N : John d} (h : S.Valid N) (q : Tuple d)
    (tree : S.Tree n) (i : Fin n) (ok : S.search P q tree = some i) :
    N (S.point q-S.point (P i)) ≤ 5*S.R := by
  induction tree with
  | fail => contradiction
  | leaf j =>
    rw [search] at ok
    split at ok
    · rename_i he; cases ok; exact (h.distance _ _).1.trans he
    · contradiction
  | fork _ r sub ih =>
    rw [search] at ok
    cases he : S.route P r q with
    | inl j =>
      simp [he] at ok
      subst j
      exact h.sound P r q _ he
    | inr b => exact ih b (by simpa [he] using! ok)

theorem Shrinks.strict {X : Group n} {r : S.Rule n}
    (h : S.Shrinks P X r) (hx : X.Nonempty) (b : Bool) :
    (S.child P X r b).card < X.card := by
  have hp : 0 < (X.card:ℝ) := by exact_mod_cast hx.card_pos
  exact_mod_cast (show ((S.child P X r b).card:ℝ) < X.card by linarith [h b])

theorem Shrinks.enough {X : Group n} {r : S.Rule n}
    (h : S.Shrinks P X r) (b : Bool) (ht : Enough X.card (t+1)) :
    Enough (S.child P X r b).card t := by
  unfold Enough at *
  rw [pow_succ] at ht
  linarith [mul_le_mul_of_nonneg_right (h b) (by positivity : 0 ≤ (4095/4096:ℝ)^t)]

end Setup
end
end NormANN
