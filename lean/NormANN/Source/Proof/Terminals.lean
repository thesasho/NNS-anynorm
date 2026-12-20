import NormANN.Source.Proof.Siblings

namespace NormANN.Source.Build
open WordRam RamLang Port Arithmetic Distance
open Solver (Problem livePaint)
open Asm (Zone Segment ids ids_length span footprint capacity arena)
open scoped Classical

set_option maxHeartbeats 3000000
set_option maxRecDepth 26000

open Asm (cap_ge stride_min blockSpan)

def price (d k : Nat) := nodeWork d k 1+1200
def growWork (d k sz t : Nat) := ((3*t+1)*sz+1)*price d k

theorem node_price (d k sz : Nat) : nodeWork d k sz+1040 ≤ (sz+1)*price d k := by
  have he : nodeWork d k sz + sz*nodeWork d k 0 = sz*nodeWork d k 1 + nodeWork d k 0 := by
    unfold nodeWork drawWork chooseWork passWork
    ring
  have hm : nodeWork d k 0 ≤ nodeWork d k 1 := by
    unfold nodeWork drawWork chooseWork passWork
    have := Nat.mul_le_mul_right (trialCap k) (Nat.zero_le (classifyWork d k * 3+300))
    simp only [mul_zero,mul_one]; nlinarith
  unfold price; nlinarith

theorem grow_price (d k t : Nat) (hs : 2 ≤ sz) (hc : x+y ≤ sz) :
    (nodeWork d k sz+1040)+(growWork d k x t+growWork d k y t) ≤ growWork d k sz (t+1) := by
  refine (Nat.add_le_add_right (node_price ..) _).trans ?_
  unfold growWork
  rw [←add_mul,←add_mul]
  apply Nat.mul_le_mul_right
  nlinarith [Nat.mul_le_mul_left (3*t+1) hc]

theorem grow_min (d k sz t : Nat) : 240 ≤ growWork d k sz t :=
  le_trans (by unfold price; omega : 240 ≤ price d k) (Nat.le_mul_of_pos_left _ (by omega))

macro "open_job" h:term " at_node " a:term : tactic =>
  `(tactic| (
    run_read (($h).arena.read (x := $a) (by omega)) eqn ($h).job.first
    run_math (word_add _ _)
    run_read (($h).arena.read (x := $a+1) (by omega)) eqn ($h).job.second
    run_math (word_add _ _)
    run_read (($h).arena.read (x := $a+2) (by omega)) eqn ($h).job.size
    run_math (word_add _ _)
    run_read (($h).arena.read (x := $a+3) (by omega)) eqn ($h).job.tape
    run_math (word_add _ _)
    run_read (($h).arena.read (x := $a+4) (by omega)) eqn ($h).job.link))

variable {c : Context d w} {p a src dst free : Nat} {m t u : DataMemory w}
    {S : Setup d} {P : Fin n → Tuple d} {N : John d} {X : Group n}
    {hw : 10*digits d S.k ≤ w} {z : Fin n} {ω : S.Coins}

variable {j next : Nat}

theorem empty_run (lib : Trees c.p) (h : Queued c p S N P m X a src dst j next) (room : 304 ≤ free)
    (hw : 10*digits d S.k ≤ w) (hx : X.card = 0) (t : Nat) :
    Built c p free m S hw (.fail (n := n) 0) a src dst X.card next (growWork d S.k X.card t) := by
  have := h.zone.upper
  have := h.keep
  have := h.fit
  have := cap_ge d S.k X.card
  have := stride_min d S.k h.valid.hd
  have hw' := h.arena.width
  let u := update m (word w a) 0
  have step : Returns c (free-17) processFn [word w p,word w a] m (word w next) u 200 287 := by
    apply Run.weaken
    · open_job h at_node a
      apply Run.seq
      · apply Run.branchFalse
        · change Except.ok (word w X.card == word w 1) = _
          rw [hx]
          exact congrArg Except.ok (flag_true hw' false)
        exact Run.pure .skip
      apply Run.seq
      · apply Run.branchFalse
        · change Except.ok (Comparison.test .lt (word w 1) (word w X.card)) = _
          rw [hx]; simp [Comparison.test]
        exact Run.pure .skip
      run_write (h.write (a := a) (by omega)) eqn rfl
      exact Run.pure (.ret rfl)
    all_goals decide
  exact ⟨u,(Progress.one lib h.toTask room step).weaken (grow_min ..),
    (Changes.refl _).store (by omega) (.inl (by unfold span; omega)),
    .fail h.zone.pos (by omega) (update_same ..)⟩

theorem leaf_run (lib : Trees c.p) (h : Queued c p S N P m X a src dst j next) (room : 304 ≤ free)
    (hw : 10*digits d S.k ≤ w) (hx : X.Nonempty) (small : X.card ≤ 1) (t : Nat) :
    Built c p free m S hw (.leaf (X.min' hx)) a src dst X.card next (growWork d S.k X.card t) := by
  have := h.zone.upper
  have := h.keep
  have := h.fit
  have := cap_ge d S.k X.card
  have := stride_min d S.k h.valid.hd
  have := h.zone.seg.low
  have := h.zone.seg.end1
  have := h.top
  have len : X.card = 1 := by have := hx.card_pos; omega
  let u := put m a [1,(X.min' hx).val]
  have id : update m (word w a) (word w 1) (word w src) = word w (X.min' hx).val :=
    (update_other _ _ _ _ ((word_eq_iff_of_lt (by omega) (by omega)).not.mpr (by omega))).trans
      (h.input.min hx)
  have step : Returns c (free-17) processFn [word w p,word w a] m (word w next) u 200 287 := by
    apply Run.weaken
    · open_job h at_node a
      run_stop
      apply Run.branchTrue
      · change Except.ok (word w X.card == word w 1) = _
        simp [len]
      run_write (h.write (a := a) (by omega)) eqn rfl
      run_math (word_add _ _)
      run_read (h.arena.read (x := src) (by omega)) eqn id
      run_write (h.write (a := a+1) (by omega)) eqn rfl
      exact Run.pure (.ret rfl)
    all_goals decide
  have he := put_read (m := m) (a := a) [1,(X.min' hx).val] (by simp; omega)
  have f : Changes p d m u (span a 2) := put_frame [1,(X.min' hx).val] (by simp; omega)
  exact ⟨u,(Progress.one lib h.toTask room step).weaken (grow_min ..),
    f.mono (by unfold footprint span; omega),
    .leaf h.zone.pos (by omega) (he 0 (by simp)) (he 1 (by simp))⟩

end NormANN.Source.Build
