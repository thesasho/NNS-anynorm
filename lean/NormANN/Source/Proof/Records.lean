import NormANN.Source.Proof.Numerical
import NormANN.Placed

namespace NormANN.Source
open WordRam RamLang Port
open Distance (PointAt coords)
open Solver (Problem livePaint)

structure Records (c : Context d w) (p : Nat) (S : Setup d) (N : John d)
    (P : Fin n → Tuple d) (m : DataMemory w) : Prop extends Problem c p S N where
  params : Distance.Params d (digits d S.k) S.B S.R p m
  levels : m (word w (p+6)) = word w (NormANN.levels d)
  sample : m (word w (p+11)) = word w (sampleWords d S.k)
  legal : ∀ i, InBox (2*S.B) (P i)
  row : ∀ i, PointAt p m (4*d*i.val) (coords w (P i))
  keep : retained n d S.k ≤ p-4*d

variable {c : Context d w} {p a free : Nat} {m t : DataMemory w}
    {S : Setup d} {P : Fin n → Tuple d} {N : John d} {q : Tuple d}
    {hw : 10*digits d S.k ≤ w}

theorem Records.fit (h : Records c p S N P m) : p ≤ modulus w :=
  (Nat.le_add_right ..).trans h.arena.fit

theorem Records.read (h : Records c p S N P m) (ha : a < retained n d S.k) :
    Readable c (word w a) := h.arena.read (by have := h.keep; omega)

theorem Records.after (h : Records c p S N P m) (f : Keeps m t (livePaint p d)) :
    Records c p S N P t := by
  have := h.arena.fit
  have field (i : Nat) (hi : i < 14) : t (word w (p+i)) = m (word w (p+i)) :=
    f _ (by omega) (by unfold livePaint; omega)
  have hp := h.params
  exact ⟨h.toProblem,⟨(field 1 (by decide)).trans hp.dim,(field 3 (by decide)).trans hp.precision,
    (field 4 (by decide)).trans hp.width,(field 7 (by decide)).trans hp.digits,
    (field 13 (by decide)).trans hp.radius⟩,(field 6 (by decide)).trans h.levels,
    (field 11 (by decide)).trans h.sample,h.legal,
    fun i => (h.row i).after f (by unfold livePaint; omega) h.fit,h.keep⟩

theorem Records.placed (h : Records c p S N P m) (f : Keeps m t (livePaint p d))
    {tree : S.Tree n} (atNode : Asm.Placed (Codec.raw m) S hw (retained n d S.k) n a tree) :
    Asm.Placed (Codec.raw t) S hw (retained n d S.k) n a tree := by
  have := h.keep
  have := h.fit
  exact atNode.frame le_rfl (fun i _ hi => f _ (by omega) (by unfold livePaint; omega))

theorem Records.index (h : Records c p S N P m) (f : Keeps m t (livePaint p d))
    {trees : S.Index n} (idx : Asm.Indexed (Codec.raw m) S hw P trees) :
    Asm.Indexed (Codec.raw t) S hw P trees := by
  have := h.keep
  have := h.fit
  exact idx.frame (fun i hi => f _ (by omega) (by unfold livePaint; omega))

end NormANN.Source
