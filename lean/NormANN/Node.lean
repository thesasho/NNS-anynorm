import NormANN.TrialLaw
set_option synthInstance.maxSize 1024

namespace NormANN
open FiniteProbability
noncomputable section

open scoped Classical in
def classify (good : α → Prop) : Option α → Trial
  | none => .retry
  | some x => if good x then .keep else .lose

theorem first_lost (f : Ω → Option α) (good : α → Prop) (j : ℕ) (xs : Fin j → Ω) :
    lost (fun x => classify good (f x)) j xs ↔ ¬∃ x, firstSome f j xs = some x ∧ good x := by
  induction j with
  | zero => simp [lost,firstSome]
  | succ j ih =>
    rw [lost,firstSome]
    cases h : f (xs 0) with
    | none => simpa [classify,h,Option.or] using! ih (fun i => xs i.succ)
    | some x => by_cases hx : good x <;> simp [classify,Option.or,hx]

namespace Setup
variable (S : Setup d)

abbrev Block (n : ℕ) := Fin (trialCap S.k) → S.Draw n
def node (P : Fin n → Tuple d) (X : Group n) := firstSome (S.draw P X) (trialCap S.k)
def Good (P : Fin n → Tuple d) (X : Group n) (p q : Tuple d) (w : S.Block n) :=
  ∃ r, S.node P X w = some r ∧ S.Safe P r p q

variable {S} {N : John d} {P : Fin n → Tuple d} {X : Group n}

theorem node_shrinks (hx : X.Nonempty) {w : S.Block n} {r : S.Rule n}
    (he : S.node P X w = some r) : S.Shrinks P X r := by
  obtain ⟨i,hi⟩ := firstSome_witness _ _ _ _ he
  rw [draw,Option.bind_eq_some_iff] at hi
  obtain ⟨z,_,hz⟩ := hi
  exact test_shrinks hx hz

theorem Valid.node_success (h : S.Valid N) (P : Fin n → Tuple d) (X : Group n)
    (hx : X.Nonempty) {p q : Tuple d} (hn : N (S.point q-S.point p) ≤ 1) :
    1-1/(4096*(S.k:ℝ)) ≤ probability (S.Good P X p q) := by
  let good := fun r => S.Safe P r p q
  let f := S.draw P X
  let t := fun w => classify good (f w)
  have a : probability (fun x => t x ≠ .retry) = probability (fun x => f x ≠ none) := by
    apply probability_congr; intro x
    unfold t
    cases f x <;> simp [classify]; split <;> simp
  have b : probability (fun x => t x = .lose) =
      probability (fun x => ∃ r, f x = some r ∧ ¬ good r) := by
    apply probability_congr; intro x
    unfold t
    cases f x with
    | none => simp [classify]
    | some r => by_cases hr : good r <;> simp [classify,hr]
  obtain ⟨ha,hb⟩ := h.law P X hx hn
  have hcap := capped_node_loss t S.k h.hk (by rw [a]; exact ha) (by rw [b,a]; exact hb)
  have he : probability (lost t (trialCap S.k)) =
      1 - probability (S.Good P X p q) := by
    rw [← probability_compl]
    exact probability_congr (first_lost f good _)
  linarith

theorem Valid.singleton (h : S.Valid N) {p q : Tuple d}
    (hn : N (S.point q-S.point p) ≤ 1) : S.answers p q :=
  h.hit (by linarith [h.large])

end Setup
end
end NormANN
