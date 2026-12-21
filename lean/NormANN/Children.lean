import NormANN.Rows
namespace NormANN.Asm
open scoped Classical
noncomputable section

variable {S : Setup d} {P : Fin n → Tuple d} {X : Group n} {z : Fin n} {ω : S.Coins}

noncomputable def judgePred (S : Setup d) (P : Fin n → Tuple d) (z : Fin n) (ω : S.Coins)
    (cut side : Bool) (i : Fin n) :=
  decide ((if cut then S.paint (P z) ω (P i) else decide (S.remove (P z) (P i))) = side)

def survivors (S : Setup d) (P : Fin n → Tuple d) (X : Group n) (z : Fin n) :=
  S.child P X (.center z) false

theorem center_filter (S : Setup d) (P : Fin n → Tuple d) (X : Group n) (z : Fin n) :
    (X.filter (fun i => decide (¬S.remove (P z) (P i)))) = survivors S P X z := by
  ext i
  simp [survivors,Setup.child,Setup.side]

theorem cut_filter (S : Setup d) (P : Fin n → Tuple d) (X : Group n) (z : Fin n) (ω : S.Coins) (b : Bool) :
    (X.filter (fun i => decide (S.paint (P z) ω (P i) = b))) = S.child P X (.cut z ω) b := by
  ext i
  simp [Setup.child,Setup.side]

theorem center_empty (S : Setup d) (P : Fin n → Tuple d) (X : Group n) (z : Fin n) :
    S.child P X (.center z) true = ∅ := by
  ext i; simp [Setup.child,Setup.side]

theorem heavy_iff (hx : X.Nonempty) :
    S.Heavy P X z ↔ 2*(survivors S P X z).card ≤ X.card := by
  let p := fun i => S.remove (P z) (P i)
  have he : survivors S P X z = X.filter (fun i => ¬p i) := by
    rw [← center_filter]; ext; simp [p]
  have hr : (0:ℝ) < X.card := by exact_mod_cast hx.card_pos
  rw [Setup.Heavy,fraction X p,le_div_iff₀ hr,he]
  have hh := Finset.filter_card_add_filter_neg_card_eq_card (s := X) p
  change (1:ℝ)/2 * X.card ≤ (X.filter p).card ↔ _
  have he' : (1:ℝ)/2 * X.card ≤ (X.filter p).card ↔ X.card ≤ 2*(X.filter p).card := by
    rw [show (1:ℝ)/2 * X.card = X.card/2 by ring,div_le_iff₀ (by norm_num)]
    norm_cast; rw [mul_comm]
  rw [he']; omega

theorem balanced_iff (hx : X.Nonempty) :
    Balanced (fun i : X => S.paint (P z) ω (P i.val)) ↔
      4096*(S.child P X (.cut z ω) false).card ≤ 4095*X.card ∧
      4096*(S.child P X (.cut z ω) true).card ≤ 4095*X.card := by
  have hr : (0:ℝ) < X.card := by exact_mod_cast hx.card_pos
  have hb (b : Bool) :
      FiniteProbability.probability (fun i : X => S.paint (P z) ω (P i.val) = b) ≤ 4095/4096 ↔
      4096*(S.child P X (.cut z ω) b).card ≤ 4095*X.card := by
    rw [fraction X (fun i => S.paint (P z) ω (P i) = b),div_le_div_iff₀ hr (by norm_num),mul_comm (↑(Finset.card _) : ℝ) 4096,
      ← cut_filter]
    simp only [decide_eq_true_eq]
    norm_cast
  exact ⟨fun h => ⟨(hb false).mp (h false),(hb true).mp (h true)⟩,
    fun h b => (hb b).mpr (by cases b; exact h.1; exact h.2)⟩

end
end NormANN.Asm
