import NormANN.Rule
namespace NormANN.Setup
open FiniteProbability
noncomputable section

variable {S : Setup d} {N : John d} {P : Fin n → Tuple d} {X : Group n}

theorem Valid.heavy (h : S.Valid N)
    (hd : ¬S.Diffuse N (fun i : X => P i.val)) :
    1/2 ≤ probability (fun i : X => S.Heavy P X i.val) := by
  unfold Diffuse at hd
  push Not at hd
  obtain ⟨z,hz⟩ := hd
  refine hz.trans (probability_mono fun i hi => ?_)
  unfold Heavy
  refine hz.trans (probability_mono fun j hj => ?_)
  have ht := N.triangle (S.point (P j.val)-S.point (P i.val)) (S.point (P z.val)-S.point (P i.val))
  rw [sub_sub_sub_cancel_right,N.rev (S.point (P z.val))] at ht
  have hu : N (S.point (P j.val)-S.point (P i.val)) ≤ 2*S.R := by linarith
  have hm := max_le (by linarith [h.large] : (S.R:ℝ) ≤ 2*S.R) hu
  apply (h.distance _ _).2.trans
  linarith [h.large]

theorem Valid.accept (h : S.Valid N) (P : Fin n → Tuple d) (X : Group n) (hx : X.Nonempty) :
    1/1024 ≤ probability (fun w : X × S.Coins => S.test P X w.1.val w.2 ≠ none) := by
  letI : Nonempty X := hx.to_subtype
  by_cases hd : S.Diffuse N (fun i : X => P i.val)
  · refine (h.balance _ hd).trans (probability_mono fun w hw => ?_)
    simp only [test,hw]
    split <;> simp
  · have ht := h.heavy hd
    have he : probability (fun w : X × S.Coins => S.Heavy P X w.1.val) =
        probability (fun i : X => S.Heavy P X i.val) := by
      unfold probability; rw [mean_prod]; apply mean_congr; intro i
      by_cases hh : S.Heavy P X i.val <;> simp [hh]
    refine le_trans (by rw [he]; linarith) (probability_mono (E := fun w : X × S.Coins =>
      S.Heavy P X w.1.val) fun w hw => ?_)
    simp [test,hw]

theorem Valid.unsafe (h : S.Valid N) (P : Fin n → Tuple d) (X : Group n)
    (hx : X.Nonempty) {p q : Tuple d} (hn : N (S.point q-S.point p) ≤ 1) :
    probability (fun w : X × S.Coins =>
      ∃ r, S.test P X w.1.val w.2 = some r ∧ ¬ S.Safe P r p q) ≤ 3*θ S.k/4 := by
  letI : Nonempty X := hx.to_subtype
  rw [probability_prod]
  refine mean_le fun i => le_trans (probability_mono ?_) (h.near q p (P i.val) hn)
  rintro ω ⟨r,hr,hu⟩
  intro he
  apply hu
  unfold test at hr
  split at hr
  · cases hr; exact h.center_safe P _ hn
  · split at hr
    · cases hr
      intro b hb
      simpa only [route,side,he,Sum.inr.injEq,Option.some.injEq] using hb
    · contradiction

abbrev Draw (S : Setup d) (n : ℕ) := Selector n × S.Coins

def draw (S : Setup d) (P : Fin n → Tuple d) (X : Group n) (w : S.Draw n) :=
  (pick X w.1).bind fun i => S.test P X i.val w.2

theorem Valid.law (h : S.Valid N) (P : Fin n → Tuple d) (X : Group n)
    (hx : X.Nonempty) {p q : Tuple d} (hn : N (S.point q-S.point p) ≤ 1) :
    1/4096 ≤ probability (fun w => S.draw P X w ≠ none) ∧
    probability (fun w => ∃ r, S.draw P X w = some r ∧ ¬ S.Safe P r p q) ≤
      3/(16384*(S.k:ℝ))*probability (fun w => S.draw P X w ≠ none) := by
  let f (a : Option X) (ω : S.Coins) := a.bind fun i => S.test P X i.val ω
  have ha := pick_law X hx (fun a ω => f a ω ≠ none) (by simp [f])
  have hb := pick_law X hx (fun a ω => ∃ r, f a ω = some r ∧ ¬ S.Safe P r p q) (by simp [f])
  change 1/4096 ≤ probability (fun w : S.Draw n => f (pick X w.1) w.2 ≠ none) ∧
    probability (fun w : S.Draw n => ∃ r, f (pick X w.1) w.2 = some r ∧ ¬ S.Safe P r p q) ≤
      3/(16384*(S.k:ℝ))*probability (fun w : S.Draw n => f (pick X w.1) w.2 ≠ none)
  rw [ha,hb]
  simp only [f,Option.bind_some]
  have hv := validity_half hx.card_pos
  constructor
  · nlinarith [h.accept P X hx]
  · rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    refine (h.unsafe P X hx hn).trans ?_
    calc
      _ = 3/(16384*(S.k:ℝ))*(1/1024) := by unfold θ; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h.accept P X hx) (by positivity)
end
end NormANN.Setup
