import NormANN.Source.Proof.Solver

namespace NormANN.Source.Solver
open WordRam RamLang Port Arithmetic Wide Objective
open Distance (PointAt Coords Params)

set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

def q (w u : Nat) := word w 16 * factor (word w w) u 29
def diff (u : Nat) (value j : Word w) :=
  let sq := q w u * q w u
  let offset := word w 8 * sq
  let lhs := factor (word w w) u 4 * (value * absolute (word w w) value + offset) + offset
  lhs - (j+1) * (word w 16 * sq)

variable {c : Context d w} {p x y free u level draw : Nat} {m t : DataMemory w}
    {X Y : Coords d w} {a : Digits w}
variable {v g acc : SmallVec w d} {z : Tuple d} {N : John d} {V : Tuple d × ℤ}

theorem flag_zero (hw : 5 < modulus w) (b : Bool) : (flag w b == 0) = !b := by
  cases b <;> simp [flag,width_ne_zero hw]

theorem mark_run (lib : Library c.p) (hw : 5 < modulus w) (room : 14 ≤ free)
    (u : Nat) (value j : Word w) :
    Returns c free markFn [word w w,factor (word w w) u 4,q w u*q w u,value,j] m
      (Wide.mark (word w w) u value j) m 320 14 := by
  let width := word w w
  have neg := nonnegative_run (m := m) (free := free-6) lib.objective (by omega) width value
  have cmp := nonnegative_run (m := m) (free := free-6) lib.objective (by omega) width (diff u value j)
  have eq : Wide.mark width u value j = if positive width (diff u value j) then -1 else 1 := rfl
  rw [eq]
  by_cases hv : positive width value = true <;> by_cases hc : positive width (diff u value j) = true
  all_goals
    apply Run.weaken
    · run_pure
      invoke_fn lib.nonnegative from_lib lib with_frame 6 using neg
      apply Run.seq
      · first
        | apply Run.branchFalse
          · change Except.ok (flag w (positive width value) == 0) = _
            rw [flag_zero hw,hv]; rfl
          exact Run.pure .skip
        | apply Run.branchTrue
          · change Except.ok (flag w (positive width value) == 0) = _
            rw [flag_zero hw,Bool.eq_false_iff.mpr hv]; rfl
          exact Run.pure (Eval.binary rfl rfl (show (0 : Word w)-value = -value by simp) rfl)
      iterate 8 run_pure
      run_locals
      apply Run.seq
      · refine Run.pure (Eval.binary (v := diff u value j) rfl rfl ?_ rfl)
        unfold diff absolute
        first | rw [ite_eq_left hv] | rw [ite_eq_right hv]
        rfl
      invoke_fn lib.nonnegative from_lib lib with_frame 6 using cmp
      first
      | rw [ite_eq_left hc]
        run_stop
        apply Run.branchTrue
        · change Except.ok (flag w (positive width (diff u value j)) == 1) = _
          rw [flag_true hw,hc]
        run_math (show (0 : Word w) - 1 = -1 by simp)
        exact Run.pure (.ret rfl)
      | rw [ite_eq_right hc]
        apply Run.seq
        · apply Run.branchFalse
          · change Except.ok (flag w (positive width (diff u value j)) == 1) = _
            rw [flag_true hw,Bool.eq_false_iff.mpr hc]
          exact Run.pure .skip
        exact Run.pure (.ret rfl)
    all_goals decide

end NormANN.Source.Solver
