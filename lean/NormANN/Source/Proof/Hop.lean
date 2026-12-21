import NormANN.Source.Proof.Records
import NormANN.Source.Algorithm.Path

namespace NormANN.Source.Query
open WordRam RamLang Port Arithmetic Distance
open Solver (Problem livePaint)
open scoped Classical

set_option maxHeartbeats 2500000
set_option maxRecDepth 24000

def pathFn := Algorithm.path.functions[35]'(by decide)

structure Library (p : Port.Program) : Prop extends solver : Solver.Library p where
  search : p.table.functions[35]? = some pathFn

structure Input (c : Context d w) (p : Nat) (S : Setup d) (N : John d)
    (P : Fin n → Tuple d) (q : Tuple d) (m : DataMemory w) : Prop extends Records c p S N P m where
  query : PointAt p m (retained n d S.k) (coords w q)
  inBox : InBox (2*S.B) q

abbrev Temp (w : Nat) := Fin 9 → Option (Word w)

def state (n d k p a : Nat) (r : Temp w) : Locals w :=
  [p,retained n d k,a,4*d,d,p+1,stride d k,sampleWords d k,p+11].map (some ∘ word w) ++
    [r 0,r 1,r 2,r 3,r 4,r 5,r 6,r 7,r 8]

def loop := firstLoop (atStep 6 pathFn.body)
def hop := loopBody loop
def hopWork (d k : Nat) := Solver.work d (digits d k) + 140

def answer (w : Nat) (ans : Option (Fin n)) := word w (ans.elim 0 fun i => i.val+1)

variable {c : Context d w} {p a free : Nat} {m t : DataMemory w}
    {S : Setup d} {P : Fin n → Tuple d} {N : John d} {q : Tuple d}
    {hw : 10*digits d S.k ≤ w}

theorem Input.after (h : Input c p S N P q m) (f : Keeps m t (livePaint p d)) :
    Input c p S N P q t :=
  ⟨h.toRecords.after f,h.query.after f (by unfold livePaint; omega) h.fit,h.inBox⟩

theorem tag_ne (h : 5 < modulus w) (hi : i ≤ 5) (hj : j ≤ 5) (ne : i ≠ j) :
    (word w i == word w j) = false :=
  Bool.eq_false_iff.mpr (mt (beq_iff_eq.trans (word_eq_iff_of_lt (by omega) (by omega))).mp ne)

theorem fail_run (h : Input c p S N P q m) (ha : a < retained n d S.k)
    (tag : Codec.raw m a = 0) (r : Temp w) :
    Run c free hop (state n d S.k p a r) m (.returned 0) m (hopWork d S.k) 204 := by
  apply Run.weaken
  · run_read (h.read ha) eqn tag
    run_stop
    apply Run.branchTrue
    · change Except.ok ((0 : Word w) == 0) = _
      simp
    exact Run.pure (.ret rfl)
  · unfold hopWork
    run_cost
  all_goals decide

macro "read_node" arena:term " bound_by " ha:term " tag_is " tag:term " id_is " id:term
    " nonzero_by " ne:term : tactic =>
  `(tactic| (run_read (($arena).read (by have := $ha; omega)) eqn $tag
             apply Run.seq
             · apply Run.branchFalse
               · exact congrArg Except.ok $ne
               exact Run.pure .skip
             run_math (word_add _ _)
             run_read (($arena).read $ha) eqn $id
             run_math (word_mul _ _)))

theorem near_run (lib : Library c.p) (h : Input c p S N P q m) (room : 204 ≤ free)
    (hi : a+1 < retained n d S.k) (i : Fin n) (id : Codec.raw m (a+1) = word w i.val)
    (kind : k = 1 ∨ k = 2) (tag : Codec.raw m a = word w k) (r : Temp w) :
    ∃ t r', Run c free hop (state n d S.k p a r) m
      (if S.answers (P i) q then .returned (word w (i.val+1)) else
       if k = 1 then .returned 0 else .next (state n d S.k p (a+stride d S.k) r'))
      t (hopWork d S.k) 204 1 ∧ Keeps m t (livePaint p d) := by
  obtain ⟨t,b,run,frame,eq⟩ := Solver.check_stored (free := free-12) lib.solver h.toProblem
    (by omega) h.params h.query (h.row i) h.inBox (h.legal i) (by decide : 5 ≤ 5)
  have check := run.release
  have ans : b = true ↔ S.answers (P i) q := by simpa only [Setup.answers,Nat.cast_ofNat] using! eq
  let tmp : Temp w := ![some (word w k),some (word w i.val),some (word w (a+1)),
      some (word w (4*d*i.val)),r 4,r 5,r 6,some (flag w b),r 8]
  refine ⟨t,tmp,?_,frame⟩
  have hw := h.arena.width
  have ne := tag_ne (i := k) (j := 0) hw (by omega) (by omega) (by omega)
  have cut := tag_ne (i := k) (j := 3) hw (by omega) (by omega) (by omega)
  by_cases hit : S.answers (P i) q
  · rw [ite_eq_left hit]
    apply Run.weaken
    · read_node h bound_by hi tag_is tag id_is id nonzero_by ne
      apply Run.branchFalse
      · exact congrArg Except.ok cut
      invoke_fn lib.checkFn from_lib lib with_frame 12 using check
      run_stop
      apply Run.branchTrue
      · change Except.ok (flag w b == 1) = _
        rw [flag_true hw,ans.mpr hit]
      run_math (word_add _ _)
      exact Run.pure (.ret rfl)
    · unfold hopWork
      run_cost
    all_goals decide
  rw [ite_eq_right hit]
  by_cases leaf : k = 1
  all_goals
    apply Run.weaken
    · read_node h bound_by hi tag_is tag id_is id nonzero_by ne
      apply Run.branchFalse
      · exact congrArg Except.ok cut
      invoke_fn lib.checkFn from_lib lib with_frame 12 using check
      apply Run.seq
      · apply Run.branchFalse
        · change Except.ok (flag w b == 1) = _
          rw [flag_true hw,Bool.eq_false_iff.mpr (mt ans.mp hit)]
        exact Run.pure .skip
      first
      | rw [ite_eq_left leaf]
        run_stop
        apply Run.branchTrue
        · change Except.ok (word w k == word w 1) = _
          simp [leaf]
        exact Run.pure (.ret rfl)
      | rw [ite_eq_right leaf]
        apply Run.seq
        · apply Run.branchFalse
          · exact congrArg Except.ok (tag_ne (i := k) (j := 1) hw (by omega) (by omega) leaf)
          exact Run.pure .skip
        run_locals
        exact Run.pure (Eval.binary rfl rfl (word_add _ _) rfl)
    · unfold hopWork
      run_cost
    all_goals decide

end NormANN.Source.Query
