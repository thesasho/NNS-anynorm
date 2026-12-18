import NormANN.WordObjective
namespace NormANN
open WordRam Wide IntMap

namespace Wide
abbrev SmallVec (w d : ℕ) := Fin d → Word w

def perturbWords (width : Word w) (u : ℕ) (x : SmallVec w d) (j : (config u).Draw d) :=
  fun i => x i * factor width u 4 + word w 16 * (word w (j i).val + 1)
def bump (y : SmallVec w d) (i : Fin d) (a : Word w) :=
  fun t => y t + if t = i then a else 0
def gap (width center plus minus : Word w) :=
  positive width (word w 12 - ((plus-center) - (center-minus)))

def attempt (width : Word w) (u : ℕ) (f : SmallVec w d → Word w) (x : SmallVec w d)
    (j : (config u).Draw d) : Option (SmallVec w d) :=
  let y := perturbWords width u x j
  let c := f y
  let right := fun i => f (bump y i (word w 16))
  let left := fun i => f (bump y i (-word w 16))
  if ∀ i, gap width c (right i) (left i) then some (fun i => right i-c) else none

theorem bits_sub (w : ℕ) (x y : ℤ) :
    BitVec.ofInt w x - BitVec.ofInt w y = BitVec.ofInt w (x-y) := by
  simp [BitVec.sub_eq_add_neg,sub_eq_add_neg,BitVec.ofInt_neg,BitVec.ofInt_add]

theorem perturb_eq (h : Cap w u) (x : Tuple d) (j : (config u).Draw d) :
    perturbWords (word w w) u (bits w x) j = bits w (shift u x j) := by
  funext i
  simp only [perturbWords,bits,shift,factor_eq h (by decide : 4 ≤ 256),BitVec.ofInt_add,
    BitVec.ofInt_mul,BitVec.ofInt_natCast]
  rfl

theorem bump_eq (y : Tuple d) (i : Fin d) (a : ℤ) :
    bump (bits w y) i (BitVec.ofInt w a) = bits w (changeAt y i a) := by
  funext t
  by_cases ht : t=i <;> simp [bump,bits,ht,changeAt,BitVec.ofInt_add]

theorem gap_eq (h : Cap w u) {x y z : ℤ}
    (hx : Mag u 46 x) (hy : Mag u 46 y) (hz : Mag u 46 z) :
    gap (word w w) (BitVec.ofInt w x) (BitVec.ofInt w y) (BitVec.ofInt w z) ↔
      (y-x)-(x-z) ≤ 12 := by
  have hl : Mag u 1 12 := by rw [Mag,pow_one]; norm_num; linarith [h.base]
  have he := (hl.incBy (by decide : 1 ≤ 48)).minus ((hy.minus hx h).minus (hx.minus hz h) h) h
  rw [gap,positive_iff (by have := h.width; omega),bits_sub,bits_sub,bits_sub,
    show word w 12 = BitVec.ofInt w 12 by rfl,bits_sub,h.signed (by decide) he,sub_nonneg]

end Wide

namespace Domain
variable {N : John d} {a : Tuple d → ℤ} {v : Tuple d × ℤ}
    {x : Point w d} {den : Digits w}
    (h : Domain w u l N a v)
include h

theorem stencil {z : Tuple d} (hz : Box 2 (lift (U u) z)) (j : (config u).Draw d) :
    let y := shift u z j
    Box 3 (lift (D u) y) ∧ ∀ i, Box 3 (lift (D u) (changeAt y i 16)) ∧
      Box 3 (lift (D u) (changeAt y i (-16))) := by
  have he := (h.params.locality hz j).2
  rw [shift_eq] at he
  exact ⟨he.1,fun i => by rw [← forward_eq,← backward_eq]; exact he.2 i⟩

theorem attempt_eq (hx : ∀ i, Rep u 34 (x i) (v.1 i)) (hd : Rep u 40 den v.2)
    {z : Tuple d} (hz : Box 2 (lift (U u) z)) (j : (config u).Draw d) :
    attempt (word w w) u (objective (word w w) u l a x den) (bits w z) j =
      (tryStep u (cost u l a v) z j).map (bits w) := by
  let y := shift u z j
  let f := cost u l a v
  let g := objective (word w w) u l a x den
  obtain ⟨hc,he⟩ := h.stencil hz j
  have eq0 : g (bits w y) = BitVec.ofInt w (f y) := (h.objective_eq hx hd hc).2
  have eqp (i : Fin d) : g (bump (bits w y) i (word w 16)) =
      BitVec.ofInt w (f (changeAt y i 16)) := by
    rw [show word w 16 = BitVec.ofInt w 16 by rfl,bump_eq]
    exact (h.objective_eq hx hd (he i).1).2
  have eqm (i : Fin d) : g (bump (bits w y) i (-word w 16)) =
      BitVec.ofInt w (f (changeAt y i (-16))) := by
    rw [show -word w 16 = BitVec.ofInt w (-16) by rw [BitVec.ofInt_neg]; rfl,bump_eq]
    exact (h.objective_eq hx hd (he i).2).2
  have iff (i : Fin d) : gap (word w w) (BitVec.ofInt w (f y))
      (BitVec.ofInt w (f (changeAt y i 16))) (BitVec.ofInt w (f (changeAt y i (-16)))) ↔
      ahead f y i - back f y i ≤ 12 :=
    gap_eq h.cap (h.cost_bound hc) (h.cost_bound (he i).1) (h.cost_bound (he i).2)
  unfold attempt tryStep
  rw [perturb_eq h.cap]
  simp only [show shift u z j = y by rfl, show objective (word w w) u l a x den = g by rfl,
    show cost u l a v = f by rfl,eq0,eqp,eqm,iff,bits_sub]
  split <;> rfl

end Domain
end NormANN
