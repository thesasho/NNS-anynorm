import NormANN.Source.Proof.Solver

namespace NormANN.Source.Solver
open WordRam RamLang Port Arithmetic Wide Objective
open Distance (PointAt Coords Params)

set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

variable {c : Context d w} {p x y free u level draw : Nat} {m t : DataMemory w}
    {X Y : Coords d w} {a : Digits w}
variable {v g acc : SmallVec w d} {z : Tuple d} {N : John d} {V : Tuple d × ℤ}

theorem clamp_run (lib : Library c.p) (hw : 5 < modulus w) (room : 14 ≤ free)
    (b value : Word w) :
    Returns c free clampFn [word w w,b,value] m (Wide.clamp (word w w) b value) m 280 14 := by
  have hi := nonnegative_run (m := m) (free := free-6) lib.objective (by omega) (word w w) (value-b)
  have lo := nonnegative_run (m := m) (free := free-6) lib.objective (by omega) (word w w) (value+b)
  unfold Wide.clamp
  by_cases hb : positive (word w w) (value-b) = true
  · rw [ite_eq_left hb]
    apply Run.weaken
    · run_pure
      invoke_fn lib.nonnegative from_lib lib with_frame 6 using hi
      run_stop
      apply Run.branchTrue
      · change Except.ok (flag w (positive (word w w) (value-b)) == 1) = _
        rw [flag_true hw,hb]
      exact Run.pure (.ret rfl)
    all_goals decide
  rw [ite_eq_right hb]
  by_cases hl : positive (word w w) (value+b) = true
  all_goals
    apply Run.weaken
    · run_pure
      invoke_fn lib.nonnegative from_lib lib with_frame 6 using hi
      apply Run.seq
      · apply Run.branchFalse
        · change Except.ok (flag w (positive (word w w) (value-b)) == 1) = _
          rw [flag_true hw,Bool.eq_false_iff.mpr hb]
        exact Run.pure .skip
      run_pure
      invoke_fn lib.nonnegative from_lib lib with_frame 6 using lo
      first
      | rw [ite_eq_left hl]
        run_stop
        apply Run.branchTrue
        · change Except.ok (flag w (positive (word w w) (value+b)) == 1) = _
          rw [flag_true hw,hl]
        exact Run.pure (.ret rfl)
      | rw [ite_eq_right hl]
        apply Run.seq
        · apply Run.branchFalse
          · change Except.ok (flag w (positive (word w w) (value+b)) == 1) = _
            rw [flag_true hw,Bool.eq_false_iff.mpr hl]
          exact Run.pure .skip
        run_math (show (0 : Word w) - b = -b by simp)
        exact Run.pure (.ret rfl)
    all_goals decide

/-- A prefix of both the iterate and its sum has been replaced. -/
def updated (p d limit i : Nat) :=
  (i < p-4*d ∨ p-4*d+limit ≤ i) ∧ (i < p-3*d ∨ p-3*d+limit ≤ i)

structure Vectors (p n : Nat) (m s : DataMemory w) (v acc : SmallVec w d) : Prop where
  keep : Keeps m s (updated p d n)
  iter : ∀ i : Fin d, i.val < n → s (word w (p-4*d+i.val)) = v i
  sum : ∀ i : Fin d, i.val < n → s (word w (p-3*d+i.val)) = acc i

theorem Vectors.start (p : Nat) (m : DataMemory w) (v acc : SmallVec w d) :
    Vectors p 0 m m v acc := ⟨Keeps.refl m,fun _ hi => by omega,fun _ hi => by omega⟩

theorem Vectors.step (h : Arena c p) (i : Fin d) (vec : Vectors p i.val m t v acc) :
    Vectors p (i.val+1) m (WordRam.update (WordRam.update t (word w (p-3*d+i.val)) (acc i))
      (word w (p-4*d+i.val)) (v i)) v acc := by
  have := h.fit
  have := h.protect
  refine ⟨?_,?_,?_⟩
  · apply Keeps.store _ (by omega) (by unfold updated; omega)
    apply Keeps.store _ (by omega) (by unfold updated; omega)
    exact vec.keep.mono (by unfold updated; omega)
  · intro k hk
    by_cases he : k = i
    · rw [he,update_same]
    rw [update_other _ _ _ _ ((word_eq_iff_of_lt (by omega) (by omega)).not.mpr (by omega)),
        update_other _ _ _ _ ((word_eq_iff_of_lt (by omega) (by omega)).not.mpr (by omega)),
        vec.iter k (by omega)]
  · intro k hk
    rw [update_other _ _ _ _ ((word_eq_iff_of_lt (by omega) (by omega)).not.mpr (by omega))]
    by_cases he : k = i
    · rw [he,update_same]
    rw [update_other _ _ _ _ ((word_eq_iff_of_lt (by omega) (by omega)).not.mpr (by omega)),
      vec.sum k (by omega)]

theorem Vectors.done (h : Arena c p) (vct : Vectors p d m t v acc) :
    Keeps m t (fixed p d) ∧ VectorAt t (p-4*d) v ∧ VectorAt t (p-3*d) acc :=
  ⟨vct.keep.mono (by have := h.protect; unfold updated fixed; omega),fun i => vct.iter i i.isLt,fun i => vct.sum i i.isLt⟩

end NormANN.Source.Solver
