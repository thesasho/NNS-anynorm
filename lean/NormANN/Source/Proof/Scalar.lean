import NormANN.Source.Proof.Distance
import NormANN.Source.Algorithm.Objective
import NormANN.Schedule

namespace NormANN.Source.Objective
open WordRam RamLang Port Arithmetic Wide
open Distance (PointAt Coords Params tempLive)

set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

def nonnegative := Algorithm.objective.functions[20]'(by decide)
def signedShift := Algorithm.objective.functions[21]'(by decide)
def sampleAt := Algorithm.objective.functions[22]'(by decide)
def objectiveWord := Algorithm.objective.functions[23]'(by decide)
def objectiveReply := Algorithm.objective.functions[24]'(by decide)
def evaluateAt := Algorithm.objective.functions[25]'(by decide)
def attemptFn := Algorithm.objective.functions[26]'(by decide)

structure Library (p : Port.Program) : Prop extends distance : Distance.Library p where
  nonnegative : p.table.functions[20]? = some Objective.nonnegative
  signedShift : p.table.functions[21]? = some Objective.signedShift
  sampleAt : p.table.functions[22]? = some Objective.sampleAt
  objectiveWord : p.table.functions[23]? = some Objective.objectiveWord
  objectiveReply : p.table.functions[24]? = some Objective.objectiveReply
  evaluateAt : p.table.functions[25]? = some Objective.evaluateAt
  attemptFn : p.table.functions[26]? = some Objective.attemptFn

variable {c : Context d w} {p x y free u level draw : Nat} {m t : DataMemory w}
    {X Y : Coords d w} {a : Digits w}

theorem nonnegative_run (lib : Library c.p) (room : 8 ≤ free) (width v : Word w) :
    Returns c free nonnegative [width,v] m (flag w (positive width v)) m 80 8 := by
  by_cases pos : positive width v = true
  all_goals
    apply Run.weaken
    · run_pure
      invoke_fn lib.power from_lib lib with_frame 8 using (power_run _ _)
      first
      | apply Run.stop; swap; exact trivial
        apply Run.branchTrue
        · exact congrArg Except.ok pos
        rw [pos,flag]
        exact Run.pure (.ret rfl)
      | apply Run.seq
        · apply Run.branchFalse
          · exact congrArg Except.ok (Bool.eq_false_iff.mpr pos)
          exact Run.pure .skip
        rw [Bool.eq_false_iff.mpr pos,flag]
        exact Run.pure (.ret rfl)
    all_goals decide

theorem shift_run (lib : Library c.p) (hw : 5 < modulus w) (room : 14 ≤ free)
    (width v count : Word w) :
    Returns c free signedShift [width,v,count] m (arshift width v count) m 160 14 := by
  have check := nonnegative_run (free := free-6) (m := m) lib (by omega) width v
  by_cases pos : positive width v = true
  · apply Run.weaken
    · invoke_fn lib.nonnegative from_lib lib with_frame 6 using check
      apply Run.stop; swap; exact trivial
      apply Run.branchTrue
      · change Except.ok (flag w (positive width v) == 1) = _
        rw [flag_true hw,pos]
      run_pure
      rw [arshift,ite_eq_left pos]
      exact Run.pure (.ret rfl)
    all_goals decide
  · apply Run.weaken
    · invoke_fn lib.nonnegative from_lib lib with_frame 6 using check
      apply Run.seq
      · apply Run.branchFalse
        · change Except.ok (flag w (positive width v) == 1) = _
          rw [flag_true hw,Bool.eq_false_iff.mpr pos]
        exact Run.pure .skip
      iterate 5 run_pure
      rw [arshift,ite_eq_right pos]
      exact Run.pure (.ret rfl)
    all_goals decide

def convert (u : Nat) (v s : Word w) :=
  let width := word w w
  arshift width (word w 512 * factor width u 7 * v + s + word w 16 * factor width u 12)
    (word w (12*u+5))

theorem reply_run (lib : Library c.p) (hw : 5 < modulus w) (room : 26 ≤ free)
    (u : Nat) (v s : Word w) :
    Returns c free objectiveReply [word w w,word w u,v,s] m (convert u v s) m 380 26 := by
  apply Run.weaken
  · run_math (word_mul _ _)
    invoke_fn lib.power from_lib lib with_frame 8 using (power_run _ _)
    iterate 3 run_pure
    run_math (word_mul _ _)
    invoke_fn lib.power from_lib lib with_frame 8 using (power_run _ _)
    iterate 2 run_pure
    run_math (word_mul _ _)
    run_math (word_add _ _)
    invoke_fn lib.signedShift from_lib lib with_frame 12 using
      (shift_run (free := free-12) lib hw (by omega) _ _ _)
    exact Run.pure (.ret rfl)
  all_goals decide

end NormANN.Source.Objective
