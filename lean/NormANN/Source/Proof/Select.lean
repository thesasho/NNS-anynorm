import NormANN.Source.Proof.Compare

namespace NormANN.Source.Arithmetic
open WordRam RamLang Port Wide

variable {c : Context d w} {m : DataMemory w} {x y o free : Nat} {a b : Digits w}

theorem width_ne_zero (hw : 5 < modulus w) : w ≠ 0 := by
  intro eq; simp [eq,modulus] at hw

theorem flag_true (hw : 5 < modulus w) (b : Bool) : (flag w b == 1) = b := by
  cases b <;> simp [flag,width_ne_zero hw]

theorem sign_run (lib : Library c.p) (hw : 5 < modulus w) (room : 14 ≤ free)
    (ha : View c m x a) :
    Returns c free Arithmetic.ge [word w x,word w x,0,word w w] m
      (flag w (signTest (word w w) a)) m 650 14 := by
  have eq : a-scale 0 a = a := by funext i; simp [scale]
  simpa only [eq] using! ge_run lib hw room ha ha 0

theorem compare_run (lib : Library c.p) (hw : 5 < modulus w) (room : 14 ≤ free)
    (ha : View c m x a) (hb : View c m y b) :
    Returns c free Arithmetic.ge [word w x,word w y,1,word w w] m
      (flag w (signTest (word w w) (a-b))) m 650 14 := by
  have eq : scale 1 b = b := by funext i; simp [scale]
  simpa only [eq] using! ge_run lib hw room ha hb 1

theorem abs_run (lib : Library c.p) (hw : 5 < modulus w) (room : 33 ≤ free)
    (ho : Output c o) (ha : View c m x a) (ax : Compatible o x) :
    Returns c free absFn [word w o,word w x,word w w] m (word w o)
      (save o (absWord (word w w) a) m) 1150 33 := by
  have test := sign_run (free := free-19) lib hw (by omega) ha
  have r₁ : 19 ≤ free := by omega
  have r₂ : 16 ≤ free := by omega
  unfold absWord
  split
  · rename_i h
    rw [flag,ite_eq_left h] at test
    apply Run.weaken
    · run_pure
      run_call lib.ge with_id (by rw [lib.id]; decide) with_room r₁ using test
      apply Run.seq
      · apply Run.branchFalse
        · change Except.ok ((1 : Word w) == 0) = _
          simp [width_ne_zero hw]
        exact .pure .skip
      run_call lib.linear with_id (by rw [lib.id]; decide) with_room r₂ using (copy_run hw ho ha ax)
      exact Run.pure (.ret rfl)
    all_goals decide
  · rename_i h
    rw [flag,ite_eq_right h] at test
    apply Run.weaken
    · run_pure
      run_call lib.ge with_id (by rw [lib.id]; decide) with_room r₁ using test
      apply Run.seq
      · apply Run.branchTrue
        · change Except.ok ((0 : Word w) == 0) = _
          simp
        exact .pure (.primitive (event := none) rfl)
      run_call lib.linear with_id (by rw [lib.id]; decide) with_room r₂ using (neg_run hw ho ha ax)
      exact Run.pure (.ret rfl)
    all_goals decide

theorem max_run (lib : Library c.p) (hw : 5 < modulus w) (room : 33 ≤ free)
    (ho : Output c o) (ha : View c m x a) (hb : View c m y b)
    (ax : Compatible o x) (ay : Compatible o y) :
    Returns c free maxFn [word w o,word w x,word w y,word w w] m (word w o)
      (save o (maxWord (word w w) a b) m) 1150 33 := by
  have test := compare_run (free := free-19) lib hw (by omega) ha hb
  have r₁ : 19 ≤ free := by omega
  have r₂ : 16 ≤ free := by omega
  unfold maxWord
  split
  · rename_i h
    rw [flag,ite_eq_left h] at test
    apply Run.weaken
    · run_call lib.ge with_id (by rw [lib.id]; decide) with_room r₁ using test
      apply Run.stop
      case hs => trivial
      apply Run.branchTrue
      · change Except.ok ((1 : Word w) == 1) = _
        simp
      run_call lib.linear with_id (by rw [lib.id]; decide) with_room r₂ using (copy_run hw ho ha ax)
      exact Run.pure (.ret rfl)
    all_goals decide
  · rename_i h
    rw [flag,ite_eq_right h] at test
    apply Run.weaken
    · run_call lib.ge with_id (by rw [lib.id]; decide) with_room r₁ using test
      apply Run.seq
      · apply Run.branchFalse
        · change Except.ok ((0 : Word w) == 1) = _
          simp [width_ne_zero hw]
        exact .pure .skip
      run_call lib.linear with_id (by rw [lib.id]; decide) with_room r₂ using (copy_run hw ho hb ay)
      exact Run.pure (.ret rfl)
    all_goals decide

end NormANN.Source.Arithmetic
