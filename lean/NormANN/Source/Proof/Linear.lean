import NormANN.Source.Proof.Slices

namespace NormANN.Source.Arithmetic
open WordRam RamLang Port Wide

variable {c : Context d w} {m : DataMemory w} {x y o free : Nat} {a b : Digits w}

def combination (a b : Digits w) (u v : Word w) : Digits w := fun j => u*a j + v*b j

theorem index_test (hw : 5 < modulus w) (i : Nat) (hi : i ≤ 5) :
    Comparison.test .lt (word w i) (word w 5) = decide (i < 5) := by
  simp only [Comparison.test,word_toNat_of_lt hw,word_toNat_of_lt (hi.trans_lt hw)]

set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

local macro "digit_read " h:term : tactic =>
  `(tactic| first
    | exact $h 0 (by decide)
    | exact $h 1 (by decide)
    | exact $h 2 (by decide)
    | exact $h 3 (by decide)
    | exact $h 4 (by decide))

/-- A single five-iteration loop covers copy, negation, scaling, addition
    and subtraction. Both operands are read before each destination store. -/
theorem linear_run (u v : Word w) (hw : 5 < modulus w)
    (ho : Output c o) (ha : View c m x a) (hb : View c m y b)
    (ax : Compatible o x) (ay : Compatible o y) :
    Returns c free linear [word w o,word w x,u,word w y,v] m (word w o)
      (save o (combination a b u v) m) 400 0 := by
  let z := combination a b u v
  have readA (i : Nat) (hi : i < 5) : put o z m i (word w (x+i)) = a ⟨i,hi⟩ := ha.unread ho ax ⟨i,hi⟩
  have readB (i : Nat) (hi : i < 5) : put o z m i (word w (y+i)) = b ⟨i,hi⟩ := hb.unread ho ay ⟨i,hi⟩
  apply Run.weaken
  · run_pure
    apply Run.seq
    · iterate 5
        run_locals
        apply Run.more
        · change Except.ok (Comparison.test .lt (word w _) (word w 5)) = _
          rw [index_test hw _ (by decide)]
          rfl
        · run_math (word_add _ _)
          run_math (word_add _ _)
          run_read (ha.read _ (by decide)) eqn (by digit_read readA)
          run_pure
          run_math (word_add _ _)
          run_read (hb.read _ (by decide)) eqn (by digit_read readB)
          run_pure
          run_pure
          run_write (ho.write _ (by decide)) eqn rfl
          run_locals
          exact Run.pure (Eval.binary rfl rfl (word_add _ 1) rfl)
      run_locals
      exact Run.pure (.whileFalse (by
        change Except.ok (Comparison.test .lt (word w 5) (word w 5)) = _
        rw [index_test hw _ le_rfl]
        rfl))
    · exact Run.pure (.ret rfl)
  all_goals decide


theorem scale_run (u : Word w) (hw : 5 < modulus w) (ho : Output c o)
    (ha : View c m x a) (ax : Compatible o x) :
    Returns c free linear [word w o,word w x,u,word w x,0] m (word w o)
      (save o (scale u a) m) 400 0 := by
  have eq : combination a a u 0 = scale u a := by funext i; simp [combination,scale]
  rw [←eq]
  exact linear_run u 0 hw ho ha ha ax ax

theorem copy_run (hw : 5 < modulus w) (ho : Output c o)
    (ha : View c m x a) (ax : Compatible o x) :
    Returns c free linear [word w o,word w x,1,word w x,0] m (word w o)
      (save o a m) 400 0 := by
  have eq : scale 1 a = a := by funext i; simp [scale]
  simpa only [eq] using scale_run (free := free) 1 hw ho ha ax

theorem neg_run (hw : 5 < modulus w) (ho : Output c o)
    (ha : View c m x a) (ax : Compatible o x) :
    Returns c free linear [word w o,word w x,0-1,word w x,0] m (word w o)
      (save o (-a) m) 400 0 := by
  have eq : scale (0-1) a = -a := by funext i; simp [scale,BitVec.neg_mul]
  simpa only [eq] using scale_run (free := free) (0-1) hw ho ha ax

theorem add_run (hw : 5 < modulus w) (ho : Output c o)
    (ha : View c m x a) (hb : View c m y b) (ax : Compatible o x) (ay : Compatible o y) :
    Returns c free linear [word w o,word w x,1,word w y,1] m (word w o)
      (save o (a+b) m) 400 0 := by
  have eq : combination a b 1 1 = a+b := by funext i; simp [combination]
  simpa only [eq] using linear_run (free := free) 1 1 hw ho ha hb ax ay

theorem sub_run (hw : 5 < modulus w) (ho : Output c o)
    (ha : View c m x a) (hb : View c m y b) (ax : Compatible o x) (ay : Compatible o y) :
    Returns c free linear [word w o,word w x,1,word w y,0-1] m (word w o)
      (save o (a-b) m) 400 0 := by
  have eq : combination a b 1 (0-1) = a-b := by
    funext i
    simp [combination,BitVec.neg_mul,BitVec.sub_eq_add_neg]
  simpa only [eq] using linear_run (free := free) 1 (0-1) hw ho ha hb ax ay

end NormANN.Source.Arithmetic
