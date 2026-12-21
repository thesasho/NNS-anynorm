import NormANN.OneBit
import NormANN.Tuning

namespace NormANN
open FiniteProbability
noncomputable section

structure Setup (d : ℕ) where
  k : ℕ
  B : ℕ
  oracle : Tuple d → ℤ

structure Setup.Valid (S : Setup d) (N : John d) : Prop where
  hd : 1 ≤ d
  hk : 1 ≤ S.k
  ha : Accurate N (chosen d S.k).b S.oracle

theorem decode_sub (x y : Tuple d) (B : ℕ) : decode B (x-y) = decode B x - decode B y := by
  ext i; simp [decode,vec,mul_sub]

namespace Setup
variable (S : Setup d)

abbrev Coins := (chosen d S.k).Seed d × ((Fin (levels d) × Fin d) → Fin (bins d S.k))
def R := radius d S.k
def point := decode (d := d) S.B
def dist (x y : Tuple d) := estimate S.oracle (chosen d S.k).b S.B S.R (x-y)
def map (x : Tuple d) := (chosen d S.k).apply S.oracle S.B S.R x

def paint (z : Tuple d) (ω : S.Coins) (x : Tuple d) : Bool :=
  decide (Cut.bit (bins d S.k) (S.map (x-z) ω.1) ω.2 = 1)

variable {S} {N : John d}

theorem Valid.pos (h : S.Valid N) : 0 < S.R := by
  have := h.hk
  unfold R radius levels
  positivity

theorem Valid.large (h : S.Valid N) : 1 ≤ (S.R:ℝ) := by exact_mod_cast h.pos

theorem Valid.small (h : S.Valid N) : θ S.k ≤ 1/1024 := by
  have hk : (1:ℝ) ≤ S.k := by exact_mod_cast h.hk
  unfold θ
  gcongr
  linarith

theorem Valid.distance (h : S.Valid N) (x y : Tuple d) :
    N (S.point x-S.point y) ≤ S.dist x y ∧ S.dist x y ≤
      N (S.point x-S.point y) + 1/4*max (S.R:ℝ) (N (S.point x-S.point y)) := by
  have hc := (choose h.hd h.hk).1
  have g := grid_guarantees h.ha h.hd h.pos (x-y) S.B hc.kpos hc.ksmall hc.epos hc.input hc.bits
  dsimp only at g
  rw [decode_sub] at g
  exact ⟨g.1,g.2.1⟩

theorem Valid.split (h : S.Valid N) (x y z : Tuple d) :
    let a := N.G S.R (S.point x - S.point z)
    let b := N.G S.R (S.point y - S.point z)
    let q := probability (fun ω => S.paint z ω x ≠ S.paint z ω y)
    ‖a-b‖^2/64 ≤ q + θ S.k/2 ∧ q ≤ ‖a-b‖/4 + θ S.k/2 := by
  obtain ⟨hc,he,hm⟩ := choose h.hd h.hk
  have hr : 0 < (S.R:ℝ) := by exact_mod_cast h.pos
  have len (w : Vec d) : ‖N.G S.R w‖ ≤ 2 := by nlinarith [N.bounded hr w]
  have hx := (chosen d S.k).accuracy h.ha hc S.B h.pos (x-z)
  have hy := (chosen d S.k).accuracy h.ha hc S.B h.pos (y-z)
  rw [decode_sub] at hx hy
  have hq := Cut.one_bit (x := S.map (x-z)) (y := S.map (y-z))
    (M := bins d S.k) (τ := θ S.k)
    (len (S.point x - S.point z)) (len (S.point y - S.point z)) hx.1 hy.1
    (hx.2.trans he) (hy.2.trans he) (by simpa using! hm) (by linarith [h.small])
  have iff (ω : S.Coins) : (S.paint z ω x ≠ S.paint z ω y) ↔
      Cut.bit (bins d S.k) (S.map (x-z) ω.1) ω.2 ≠ Cut.bit (bins d S.k) (S.map (y-z) ω.1) ω.2 := by
    have hh (u : Tuple d) :
        |Cut.bit (bins d S.k) (S.map (u-z) ω.1) ω.2| = 1 :=
      Cut.parity_abs (fun _ _ => Cut.mark_abs _ _) _
    unfold paint
    rcases eq_or_eq_neg_of_abs_eq (hh x) with hx|hx <;>
      rcases eq_or_eq_neg_of_abs_eq (hh y) with hy|hy <;> norm_num [hx,hy]
  dsimp only
  rw [probability_congr iff]
  exact hq

theorem Valid.near (h : S.Valid N) (x y z : Tuple d)
    (hn : N (S.point x - S.point y) ≤ 1) :
    probability (fun ω => S.paint z ω x ≠ S.paint z ω y) ≤ 3*θ S.k/4 := by
  have hr : 0 < (S.R:ℝ) := by exact_mod_cast h.pos
  have hk := h.hk
  have ht : 0 ≤ θ S.k := by unfold θ; positivity
  have he : 4*(levels d:ℝ)/S.R = θ S.k^2 := by
    unfold θ R radius
    push_cast
    have : 0 < (levels d:ℝ) := by unfold levels; positivity
    field_simp
    norm_num
  have hu := N.modulus hr (S.point x-S.point z) (S.point y-S.point z)
  rw [sub_sub_sub_cancel_right,he] at hu
  have hl := le_of_sq_le_sq (hu.trans (mul_le_of_le_one_right (sq_nonneg _) hn)) ht
  have hs := (h.split x y z).2
  linarith

end Setup
end
end NormANN
