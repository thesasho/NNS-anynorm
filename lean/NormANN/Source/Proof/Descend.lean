import NormANN.Source.Proof.Hop

namespace NormANN.Source.Query
open WordRam RamLang Port Arithmetic Distance
open Solver (Problem livePaint)
open scoped Classical

set_option maxHeartbeats 2500000
set_option maxRecDepth 24000

variable {c : Context d w} {p a free : Nat} {m t : DataMemory w}
    {S : Setup d} {P : Fin n → Tuple d} {N : John d} {q : Tuple d}
    {hw : 10*digits d S.k ≤ w}

theorem cut_run {right : Nat} (lib : Library c.p) (h : Input c p S N P q m) (room : 204 ≤ free)
    (hi : a+stride d S.k ≤ retained n d S.k) (i : Fin n) (id : Codec.raw m (a+1) = word w i.val)
    (tag : Codec.raw m a = word w 3) (ptr : Codec.raw m (a+2) = word w right)
    {coins : S.Coins} (seed : (S.sampleCodec hw).read (Codec.raw m) (a+3) = coins) (r : Temp w) :
    ∃ t r' count, Run c free hop (state n d S.k p a r) m
      (.next (state n d S.k p (if S.paint (P i) coins q then right else a+stride d S.k) r'))
      t (hopWork d S.k) 204 count ∧ Keeps m t (livePaint p d) := by
  have := h.keep
  have := h.fit
  have hs : 3 ≤ stride d S.k := Nat.le_add_right ..
  have ha : a+1 < retained n d S.k := by omega
  obtain ⟨t,k,run,_,frame⟩ := Solver.paint_stored (free := free-34) lib.solver h.toProblem
    (by omega) h.params h.levels h.query (h.row i) h.inBox (h.legal i) hw
    (b := a+3) (by unfold stride at hi; omega) seed
  have paint := run.release
  have address : t (word w (a+2)) = word w right :=
    (frame _ (by omega) (by unfold livePaint; omega)).trans ptr
  let dir := S.paint (P i) coins q
  let tmp : Temp w := ![some (word w 3),some (word w i.val),some (word w (a+1)),
    some (word w (4*d*i.val)),some (flag w dir),some (word w (a+3)),
    if dir then some (word w (a+2)) else r 6,r 7,r 8]
  refine ⟨t,tmp,k,?_,frame⟩
  have big := h.arena.width
  have ne := tag_ne (i := 3) (j := 0) big (by omega) (by omega) (by omega)
  change Run _ _ _ _ _ (.next (state _ _ _ _ (if dir then _ else _) tmp)) _ _ _ _
  by_cases go : dir = true
  all_goals
    apply Run.weaken
    · read_node h bound_by ha tag_is tag id_is id nonzero_by ne
      apply Run.branchTrue
      · change Except.ok (word w 3 == word w 3) = _
        simp
      run_math (word_add _ _)
      invoke_fn lib.paintFn from_lib lib with_frame 34 using paint
      unfold tmp
      first
      | rw [ite_eq_left go,ite_eq_left go]
        apply Run.branchTrue
        · change Except.ok (flag w dir == 1) = _
          rw [flag_true big,go]
        run_math (word_add _ _)
        run_locals
        exact Run.read rfl (h.read (by omega)) address rfl
      | rw [ite_eq_right go,ite_eq_right go]
        apply Run.branchFalse
        · change Except.ok (flag w dir == 1) = _
          rw [flag_true big,Bool.eq_false_iff.mpr go]
        run_locals
        exact Run.pure (Eval.binary rfl rfl (word_add _ _) rfl)
    · unfold hopWork
      run_cost
    · decide
    · simp

end NormANN.Source.Query
