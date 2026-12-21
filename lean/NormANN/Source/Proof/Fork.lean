import NormANN.Source.Proof.Jobs

namespace NormANN.Source.Build
open WordRam RamLang Port Arithmetic Distance
open Solver (Problem livePaint)
open Asm (Zone Segment ids ids_length span footprint capacity arena)
open scoped Classical

set_option maxHeartbeats 3000000
set_option maxRecDepth 26000

open Asm (blockSpan cap_ge stride_min ruleId ruleTag)

structure Pushed (m : DataMemory w) (S : Setup d) (P : Fin n → Tuple d) (X : Group n)
    (r : S.Rule n) (a src dst j next : Nat) : Prop where
  fork : Asm.Forked (Codec.raw m) S r a (a+stride d S.k+capacity d S.k (S.child P X r false).card)
  left : Asm.Job (Codec.raw m) (a+stride d S.k) dst src (S.child P X r false).card (j+blockSpan d S.k)
    (a+stride d S.k+capacity d S.k (S.child P X r false).card)
  right : let l := (S.child P X r false).card
          Asm.Job (Codec.raw m) (a+stride d S.k+capacity d S.k l) (dst+l) (src+l)
            (S.child P X r true).card (j+blockSpan d S.k) next
  rowsL : Packed m dst (ids (S.child P X r false))
  rowsR : Packed m (dst+(S.child P X r false).card) (ids (S.child P X r true))

variable {c : Context d w} {p a src dst free : Nat} {m t u : DataMemory w}
    {S : Setup d} {P : Fin n → Tuple d} {N : John d} {X : Group n}
    {hw : 10*digits d S.k ≤ w} {z : Fin n} {ω : S.Coins}

variable {r : S.Rule n} {j next : Nat}

theorem fork_run (lib : Trees c.p) (h : Task c p S N P m X a src dst) (room : 12 ≤ free)
    (sp : Selected m S P X a dst r)
    (fits : stride d S.k+capacity d S.k (S.child P X r false).card+
      capacity d S.k (S.child P X r true).card ≤ capacity d S.k X.card) :
    ∃ t, Returns c free forkFn
      [word w p,word w a,word w src,word w dst,word w j,word w next,word w (ruleTag r)]
      m (word w (a+stride d S.k)) t 600 12 ∧
      Changes p d m t (footprint d S.k a src dst X.card) ∧ Pushed t S P X r a src dst j next := by
  let x := (S.child P X r false).card
  let y := (S.child P X r true).card
  let l := a+stride d S.k
  let b := l+capacity d S.k x
  let cursor := j+blockSpan d S.k
  let hdr := [ruleTag r,(ruleId r).val,b]
  let s := put m a hdr
  let t := queued s b (dst+x) (src+x) y cursor next
  let u := queued t l dst src x cursor b
  have hl : a+stride d S.k = l := rfl
  have hb : l+capacity d S.k x = b := rfl
  change stride d S.k+capacity d S.k x+capacity d S.k y ≤ _ at fits
  have := stride_min d S.k h.valid.hd
  have := cap_ge d S.k x
  have := cap_ge d S.k y
  have := h.zone.endAt
  have := h.keep
  have := h.fit
  have := h.top
  have := h.zone.seg.low'
  have := h.zone.seg.end2
  have size : x+y ≤ X.card := Setup.children ..
  have q := quota_run (c := c) (free := free-5) (m := m) (len := x) h.arena.width (by omega)
  have right := enqueue_run (free := free-12) (u := s) (a := b) (src := dst+x) (dst := src+x)
    (len := y) (j := cursor) (next := next) h.toBuilder (by omega)
  have left := enqueue_run (free := free-12) (u := t) (a := l) (src := dst) (dst := src)
    (len := x) (j := cursor) (next := b) h.toBuilder (by omega)
  have f : Changes p d m s (span a 3) := put_frame hdr (by change a+3 ≤ _; omega)
  have g : Changes p d s t (span b 5) :=
    put_frame [dst+x,src+x,y,cursor,next] (by change b+5 ≤ _; omega)
  have k : Changes p d t u (span l 5) :=
    put_frame [dst,src,x,cursor,b] (by change l+5 ≤ _; omega)
  have writes : Changes p d m u (span a (capacity d S.k X.card)) :=
    ((f.mono (by unfold span; omega)).trans (g.mono (by unfold span; omega))).trans
      (k.mono (by unfold span; omega))
  refine ⟨u,?_,writes.mono (fun _ e => .inl e),?_⟩
  · apply Run.weaken
    · run_read (h.arena.read (x := a) (by omega)) eqn sp.left
      run_math (word_add _ _)
      run_read (h.arena.read (x := a+1) (by omega)) eqn sp.right
      run_math (word_add _ _)
      run_read (h.arena.read (x := a+2) (by omega)) eqn sp.id
      run_math (word_add _ _)
      run_read (h.arena.read (x := p+11) (by omega)) eqn h.sample
      run_math (word_add _ _)
      run_math (word_add _ _)
      invoke_fn lib.quota from_lib lib with_frame 5 using q
      run_math (word_mul _ _)
      run_math (word_add _ _)
      run_math (word_add _ _)
      run_read (h.arena.read (x := p+10) (by omega)) eqn h.trials
      run_math (word_add _ _)
      run_math (word_mul _ _)
      run_math (word_add _ _)
      run_write (h.write (a := a) (by omega)) eqn rfl
      run_math (word_add _ _)
      run_write (h.write (a := a+1) (by omega)) eqn rfl
      run_math (word_add _ _)
      run_write (h.write (a := a+2) (by omega)) eqn rfl
      run_math (word_add _ _)
      run_math (word_add _ _)
      invoke_fn lib.enqueue from_lib lib with_frame 12 using right
      invoke_fn lib.enqueue from_lib lib with_frame 12 using left
      exact Run.pure (.ret rfl)
    all_goals decide
  · have get := put_read (m := m) (a := a) hdr (by change a+3 ≤ _; omega)
    have fork : Asm.Forked (Codec.raw s) S r a b :=
      ⟨get 0 (by simp [hdr]),get 1 (by simp [hdr]),get 2 (by simp [hdr]),
        sp.seed.frame (fun i _ _ => f.atLow h.fit (i := i) (by omega) (by unfold span; omega))⟩
    have job : Asm.Job (Codec.raw t) b (dst+x) (src+x) y cursor next := job_at (by omega)
    refine ⟨fork.frame ?_,job_at (by omega),job.frame ?_,sp.packedL.frame ?_,sp.packedR.frame ?_⟩
    · intro i _ hi
      exact (k.atLow h.fit (i := i) (by omega) (by unfold span; omega)).trans
        (g.atLow h.fit (by omega) (by unfold span; omega))
    · intro i _ _
      exact k.atLow h.fit (i := i) (by omega) (by unfold span; omega)
    · intro i _ hi
      rw [ids_length] at hi
      change i < dst+x at hi
      exact writes.atLow h.fit (i := i) (by omega) (by unfold span; omega)
    · intro i _ hi
      rw [ids_length] at hi
      change i < dst+x+y at hi
      exact writes.atLow h.fit (i := i) (by omega) (by unfold span; omega)

end NormANN.Source.Build
