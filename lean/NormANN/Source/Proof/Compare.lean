import NormANN.Source.Proof.Linear

namespace NormANN.Source.Arithmetic
open WordRam RamLang Port Wide
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

variable {c : Context d w} {m : DataMemory w} {x y o free : Nat} {a b : Digits w}

def flag (w : Nat) (test : Bool) : Word w := if test then 1 else 0

theorem power_run (width n : Word w) :
    Returns c free Sizing.power [width,n] m (Wide.power width n) m 33 0 := by
  apply Run.pure
  exact .sequence (.primitive (event := none) rfl)
    (.sequence (.primitive (event := none) rfl)
      (.sequence (.primitive (event := none) rfl)
        (.sequence (.primitive (event := none) rfl) (.ret rfl))))

theorem carry_run (hw : 0 < w) (u v : Word w) :
    Returns c free Carry.helper [u,v,word w w] m (carry (word w w) u v) m 66 0 := by
  rw [←Carry.fast_correct hw]
  apply Run.weaken
  · repeat' run_pure
    exact Run.pure (.ret rfl)
  all_goals rfl

private theorem finish {test : Condition} {l : Locals w} {b : Bool}
    (ht : test.eval l = .ok b) :
    Run c free (.seq (.ite test (.ret (.literal 1)) .skip) (.ret (.literal 0))) l m
      (.returned (flag w b)) m (Compiler.conditionCost test + 9) 0 := by
  cases b
  · apply Run.weaken
    · exact .seq (.branchFalse ht (.pure .skip)) (.pure (.ret rfl))
    · change Compiler.conditionCost test+2+0+7 ≤ _
      omega
    all_goals decide
  · apply Run.weaken
    · exact .stop (.branchTrue ht (.pure (.ret rfl))) trivial
    · change Compiler.conditionCost test+1+7 ≤ _
      omega
    all_goals decide

theorem View.digit (h : View c m x a) (i : Nat) (hi : i < 5) :
    m (word w (x+i)) = a ⟨i,hi⟩ := h.get ⟨i,hi⟩

/-- All four iterations use the same checked carry body. No memory writes
    are needed for the difference or for the scaled operand. -/
theorem ge_run (lib : Library c.p) (hw : 5 < modulus w) (room : 14 ≤ free)
    (ha : View c m x a) (hb : View c m y b) (v : Word w) :
    Returns c free Arithmetic.ge [word w x,word w y,v,word w w] m
      (flag w (signTest (word w w) (a-scale v b))) m 650 14 := by
  have hp : 0 < w := by
    by_contra! h
    have eq : w = 0 := by omega
    simp [eq,modulus] at hw
  have h8 : 8 ≤ free := by omega
  apply Run.weaken
  · run_read (ha.read 0 (by decide)) eqn (ha.get 0)
    run_read (hb.read 0 (by decide)) eqn (hb.get 0)
    run_pure
    run_pure
    run_pure
    apply Run.seq
    · iterate 4
        run_locals
        apply Run.more
        · change Except.ok (Comparison.test .lt (word w _) (word w 5)) = _
          rw [index_test hw _ (by decide)]
          rfl
        · run_math (word_add _ _)
          run_read (ha.read _ (by decide)) eqn (ha.digit _ (by decide))
          run_math (word_add _ _)
          run_read (hb.read _ (by decide)) eqn (hb.digit _ (by decide))
          run_pure
          run_pure
          run_call lib.carry with_id (by rw [lib.id]; decide) with_room room using (carry_run hp _ _)
          run_locals
          exact Run.pure (Eval.binary rfl rfl (word_add _ 1) rfl)
      run_locals
      exact Run.pure (.whileFalse (by
        change Except.ok (Comparison.test .lt (word w 5) (word w 5)) = _
        rw [index_test hw _ le_rfl]
        rfl))
    · run_pure
      run_call lib.power with_id (by rw [lib.id]; decide) with_room h8 using (power_run _ _)
      run_locals
      exact finish rfl
  all_goals decide

end NormANN.Source.Arithmetic
