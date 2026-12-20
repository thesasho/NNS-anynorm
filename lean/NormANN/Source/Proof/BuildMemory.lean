import NormANN.Source.Proof.Records
import NormANN.Zone

namespace NormANN.Source.Build
open WordRam RamLang Port Arithmetic Distance
open Solver (Problem livePaint)
open Asm (Zone Segment ids ids_length span footprint capacity arena)
open scoped Classical

set_option maxHeartbeats 3000000
set_option maxRecDepth 26000

abbrev bank (m : DataMemory w) : Asm.Store w := ⟨fun _ => 0,Codec.raw m⟩
abbrev Packed (m : DataMemory w) (src : Nat) (xs : List (Fin n)) := Asm.Packed (bank m) src xs

/-- Writes to a named region and to numerical workspace only. -/
def Changes (p d : Nat) (m t : DataMemory w) (region : Nat → Prop) :=
  Keeps m t (fun i => livePaint p d i ∧ ¬region i)

structure Builder (c : Context d w) (p : Nat) (S : Setup d) (N : John d)
    (P : Fin n → Tuple d) (m : DataMemory w) : Prop extends Records c p S N P m where
  openData : c.k = 0
  rand : c.l.random = randomWords n d S.k
  fitR : c.l.random < modulus w
  fitN : 4096*n < modulus w
  top : Asm.arena n d S.k ≤ p-4*d
  count : m (word w p) = word w n
  trials : m (word w (p+10)) = word w (trialCap S.k)
  trialsFit : trialCap S.k < modulus w
  heightAt : m (word w (p+8)) = word w (height n)
  copiesAt : m (word w (p+9)) = word w (copies n S.k)
  treeAt : m (word w (p+12)) = word w (treeWords n d S.k)

variable {c : Context d w} {p a src dst free : Nat} {m t u : DataMemory w}
    {S : Setup d} {P : Fin n → Tuple d} {N : John d} {X : Group n}
    {hw : 10*digits d S.k ≤ w} {z : Fin n} {ω : S.Coins}

variable {A B : Nat → Prop}

theorem Changes.refl (m : DataMemory w) : Changes p d m m A := Keeps.refl _
theorem Changes.trans (h : Changes p d m t A) (g : Changes p d t u A) :
    Changes p d m u A := Keeps.trans h g
theorem Changes.mono (h : Changes p d m t A) (f : ∀ i, A i → B i) :
    Changes p d m t B := Keeps.mono h (fun i hi => ⟨hi.1,mt (f i) hi.2⟩)
theorem Changes.store (h : Changes p d m t A) (hx : a < modulus w) (ha : A a) {v : Word w} :
    Changes p d m (update t (word w a) v) A :=
  Keeps.store h hx (fun _ hi eq => hi.2 (eq.symm ▸ ha))
theorem Changes.atLow (h : Changes p d m t A) (fit : p ≤ modulus w)
    {i : Nat} (hi : i < p-4*d) (ha : ¬A i) : t (word w i) = m (word w i) :=
  h _ (by omega) ⟨by unfold livePaint; omega,ha⟩

theorem Builder.write (h : Builder c p S N P m) (ha : a < p+256) :
    Writable c (word w a) := h.arena.write (by rw [h.openData]; omega) ha

theorem Builder.after (h : Builder c p S N P m) (f : Changes p d m t A)
    (sep : ∀ i, A i → 4*d*n ≤ i ∧ i < arena n d S.k) :
    Builder c p S N P t := by
  have top := h.top
  have := h.arena.fit
  have field (i : Nat) (hi : i < 14) : t (word w (p+i)) = m (word w (p+i)) :=
    f _ (by omega) ⟨by unfold livePaint; omega,fun ha => by have := sep _ ha; omega⟩
  have hp := h.params
  refine ⟨⟨h.toProblem,⟨(field 1 (by decide)).trans hp.dim,(field 3 (by decide)).trans hp.precision,
    (field 4 (by decide)).trans hp.width,(field 7 (by decide)).trans hp.digits,
    (field 13 (by decide)).trans hp.radius⟩,(field 6 (by decide)).trans h.levels,
    (field 11 (by decide)).trans h.sample,h.legal,?_,h.keep⟩,h.openData,h.rand,h.fitR,h.fitN,
    h.top,(field 0 (by decide)).trans h.count,(field 10 (by decide)).trans h.trials,h.trialsFit,
    (field 8 (by decide)).trans h.heightAt,(field 9 (by decide)).trans h.copiesAt,
    (field 12 (by decide)).trans h.treeAt⟩
  intro i
  have bound := Nat.mul_le_mul_left (4*d) i.isLt
  rw [Nat.mul_succ] at bound
  refine ⟨(h.row i).below,fun j l => ?_⟩
  exact (f.atLow h.fit (i := 4*d*i.val+4*j.val+l.val) (by have := (h.row i).below; omega)
    (fun ha => by have := sep _ ha; omega)).trans ((h.row i).get j l)

def patch (d k a dst len i : Nat) := span a (stride d k) i ∨ span dst len i

structure Task (c : Context d w) (p : Nat) (S : Setup d) (N : John d)
    (P : Fin n → Tuple d) (m : DataMemory w) (X : Group n) (a src dst : Nat) : Prop
    extends Builder c p S N P m where
  zone : Zone n d S.k a src dst X.card
  input : Packed m src (ids X)

theorem Task.after (h : Task c p S N P m X a src dst)
    (f : Changes p d m t (patch d S.k a dst X.card)) :
    Task c p S N P t X a src dst := by
  obtain ⟨lo,lo',he,he',disj⟩ := h.zone.seg
  have := h.zone.upper
  have := h.zone.lo
  have := h.top
  refine ⟨h.toBuilder.after f ?_,h.zone,h.input.frame ?_⟩
  · have : 4*d*n ≤ retained n d S.k := Nat.le_add_right ..
    unfold patch span Asm.arena at *
    omega
  · intro j hj hi
    rw [ids_length] at hi
    exact f.atLow h.fit (i := j) (by omega) (by unfold patch span; omega)

end NormANN.Source.Build
