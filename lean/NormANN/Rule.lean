import NormANN.Sampling
namespace NormANN
open FiniteProbability
noncomputable section

theorem fraction (X : Group n) (p : Fin n → Prop) [DecidablePred p] :
    probability (fun i : X => p i.val) = ((X.filter p).card:ℝ)/X.card := by
  have he := mean_indicator (fun i : X => p i.val)
  rw [← he,mean,Fintype.card_coe,Finset.sum_boole]
  congr 2
  apply Finset.card_bij (fun i _ => i.val)
  · exact fun i h => Finset.mem_filter.mpr ⟨i.property,(Finset.mem_filter.mp h).2⟩
  · exact fun i _ j _ h => Subtype.ext h
  · intro i h
    obtain ⟨a,b⟩ := Finset.mem_filter.mp h
    exact ⟨⟨i,a⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩,rfl⟩

namespace Setup
variable (S : Setup d)

inductive Rule (n : ℕ) where
  | center (i : Fin n)
  | cut (i : Fin n) (ω : S.Coins)

variable (P : Fin n → Tuple d)

def remove (z x : Tuple d) := S.dist x z ≤ 3*S.R
def answers (z x : Tuple d) := S.dist x z ≤ 5*S.R

def Heavy (X : Group n) (z : Fin n) :=
  1/2 ≤ probability (fun i : X => S.remove (P z) (P i.val))

open scoped Classical in
def test (X : Group n) (z : Fin n) (ω : S.Coins) : Option (S.Rule n) :=
  if S.Heavy P X z then some (.center z)
  else if Balanced (fun i : X => S.paint (P z) ω (P i.val)) then some (.cut z ω) else none

open scoped Classical in
def side (r : S.Rule n) (x : Tuple d) : Option Bool :=
  match r with
  | .center i => if S.remove (P i) x then none else some false
  | .cut i ω => some (S.paint (P i) ω x)

def child (X : Group n) (r : S.Rule n) (b : Bool) : Group n :=
  X.filter (fun i => S.side P r (P i) = some b)

open scoped Classical in
def route (r : S.Rule n) (q : Tuple d) : Fin n ⊕ Bool :=
  match r with
  | .center i => if S.answers (P i) q then .inl i else .inr false
  | .cut i ω => .inr (S.paint (P i) ω q)

def Safe (r : S.Rule n) (p q : Tuple d) : Prop :=
  ∀ b, S.route P r q = .inr b → S.side P r p = some b

def Shrinks (X : Group n) (r : S.Rule n) :=
  ∀ b, ((S.child P X r b).card:ℝ) ≤ (4095/4096) * X.card

variable {S} {N : John d} {P}

theorem test_shrinks {X : Group n} (hx : X.Nonempty) {z : Fin n} {ω : S.Coins}
    {r : S.Rule n} (ok : S.test P X z ω = some r) : S.Shrinks P X r := by
  let : Nonempty X := hx.to_subtype
  intro b
  unfold child
  rw [← div_le_iff₀ (by exact_mod_cast hx.card_pos : 0 < (X.card:ℝ)),← fraction]
  unfold test at ok
  split at ok
  · rename_i h
    cases ok
    refine le_trans (probability_mono (F := fun i : X => ¬S.remove (P z) (P i.val)) ?_) ?_
    · intro i hi h; simp [side,h] at hi
    · rw [probability_compl]
      unfold Heavy at h
      linarith
  · split at ok
    · rename_i h
      cases ok
      simpa [side] using! h b
    · contradiction

theorem child_subset (P : Fin n → Tuple d) (X : Group n) (r : S.Rule n) (b : Bool) :
    S.child P X r b ⊆ X := Finset.filter_subset _ _

theorem children (P : Fin n → Tuple d) (X : Group n) (r : S.Rule n) :
    (S.child P X r false).card + (S.child P X r true).card ≤ X.card := by
  have disj : Disjoint (S.child P X r false) (S.child P X r true) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have h := (Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2
    contradiction
  rw [← Finset.card_union_of_disjoint disj]
  exact Finset.card_le_card (Finset.union_subset (child_subset _ _ _ _) (child_subset _ _ _ _))

theorem Valid.sound (h : S.Valid N) (P : Fin n → Tuple d) (r : S.Rule n)
    (q : Tuple d) (i : Fin n) (ok : S.route P r q = .inl i) :
    N (S.point q-S.point (P i)) ≤ 5*S.R := by
  cases r with
  | cut => contradiction
  | center j =>
    simp only [route] at ok
    split at ok
    · rename_i he; cases ok; exact (h.distance q _).1.trans he
    · contradiction

theorem Valid.hit (h : S.Valid N) {z q : Tuple d}
    (hn : N (S.point q-S.point z) ≤ 4*S.R) : S.answers z q := by
  apply (h.distance q z).2.trans
  linarith [max_le (by linarith [h.large] : (S.R:ℝ) ≤ 4*S.R) hn]

theorem Valid.center_safe (h : S.Valid N) (P : Fin n → Tuple d) (i : Fin n) {p q : Tuple d}
    (hn : N (S.point q-S.point p) ≤ 1) : S.Safe P (.center i) p q := by
  intro b hb
  simp only [route] at hb
  split at hb
  · contradiction
  · rename_i bad
    cases hb
    have he : ¬S.remove (P i) p := by
      intro hh
      apply h.hit |>.mt bad
      have ht := N.triangle (S.point q-S.point (P i)) (S.point p-S.point (P i))
      rw [sub_sub_sub_cancel_right] at ht
      linarith [(h.distance p (P i)).1.trans hh,h.large]
    simp [side,he]

end Setup
end
end NormANN
