import NormANN.Source.Proof.Select

namespace NormANN.Source.Arithmetic
open WordRam RamLang Port Wide

variable {c : Context d w} {m : DataMemory w} {x y free : Nat} {a b : Digits w}

private def loop : Stmt :=
  match divFn.body with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq s _)))) => s
  | _ => .skip

private def body : Stmt :=
  match loop with
  | .while _ s => s
  | _ => .skip

private def state (x y : Nat) (bits z lo step : Word w) (n : Nat) (mid cmp : Option (Word w)) :
    Locals w :=
  [some (word w x),some (word w y),some bits,some (word w w),some z,some lo,some step,
   some (word w n),mid,cmp]

private theorem round_run (lib : Library c.p) (hw : 5 < modulus w) (room : 33 ≤ free)
    (ha : View c m x a) (hb : View c m y b) (bits z lo step : Word w)
    (mid cmp : Option (Word w)) (n : Nat) :
    let candidate := lo+step
    let ok := signTest (word w w) (a-scale candidate b)
    Run c free body (state x y bits z lo step (n+1) mid cmp) m
      (.next (state x y bits z (if ok then candidate else lo) (unsignedShiftRight step 1) n
        (some candidate) (some (flag w ok)))) m 720 33 := by
  intro candidate ok
  have r : 19 ≤ free := by omega
  have test := ge_run (free := free-19) lib hw (by omega) ha hb candidate
  have eq : (word w (n+1) - word w 1) = word w n :=
    (word_sub _ _ (by omega) (by omega)).trans (by rw [Nat.add_sub_cancel])
  by_cases check : ok = true
  all_goals
    apply Run.weaken
    · run_pure
      run_call lib.ge with_id (by rw [lib.id]; decide) with_room r using test
      apply Run.seq
      · first
        | apply Run.branchTrue
          · change Except.ok (flag w ok == 1) = _
            rw [flag_true hw,check]
          exact Run.pure (.primitive (event := none) rfl)
        | apply Run.branchFalse
          · change Except.ok (flag w ok == 1) = _
            rw [flag_true hw, Bool.eq_false_iff.mpr check]
          exact Run.pure .skip
      run_pure
      run_locals
      first | rw [ite_eq_left check] | rw [ite_eq_right check]
      exact Run.pure (Eval.binary rfl rfl eq rfl)
    all_goals decide

/-- Each positive counter executes one comparison, including on the last
    round. The two old temporary slots are immaterial to the invariant. -/
private theorem rounds_run (lib : Library c.p) (hw : 5 < modulus w) (room : 33 ≤ free)
    (ha : View c m x a) (hb : View c m y b) (bits z : Word w)
    (n : Nat) (hn : n < modulus w) (lo step : Word w) (mid cmp : Option (Word w)) :
    ∃ step' mid' cmp', Run c free loop (state x y bits z lo step n mid cmp) m
      (.next (state x y bits z (bisect (word w w) a b n lo step) step' 0 mid' cmp')) m
      (725*n+5) 33 := by
  induction n generalizing lo step mid cmp with
  | zero =>
    refine ⟨step,mid,cmp,?_⟩
    apply Run.weaken
    · exact Run.pure (.whileFalse (by change Except.ok (word w 0 != word w 0) = _; simp))
    all_goals decide
  | succ n ih =>
    let candidate := lo+step
    let ok := signTest (word w w) (a-scale candidate b)
    obtain ⟨step',mid',cmp',tail⟩ := ih (by omega) (if ok then candidate else lo)
      (unsignedShiftRight step 1) (some candidate) (some (flag w ok))
    refine ⟨step',mid',cmp',?_⟩
    have round := round_run lib hw room ha hb bits z lo step mid cmp n
    have test : (Condition.mk .ne (.local 7) (.literal 0)).eval
        (state x y bits z lo step (n+1) mid cmp) = .ok true := by
      change Except.ok (word w (n+1) != word w 0) = _
      exact congrArg Except.ok (bne_iff_ne.mpr
        ((word_eq_iff_of_lt hn (by omega)).not.mpr (by omega)))
    exact (Run.more test round tail).weaken
      (by change 5+720+(725*n+5) ≤ 725*(n+1)+5; omega) le_rfl rfl

theorem div_run (lib : Library c.p) (hw : 5 < modulus w) (room : 33 ≤ free)
    (ha : View c m x a) (hb : View c m y b) (h : bits+2 ≤ w) :
    Returns c free divFn [word w x,word w y,word w bits,word w w] m
      (quotient (word w w) a b bits) m (100+725*(bits+2)) 33 := by
  let z := Wide.power (word w w) (word w bits)
  have hz : (0 : Word w) - z = -z := by simp
  obtain ⟨step',mid',cmp',run⟩ := rounds_run lib hw room ha hb (word w bits) z (bits+2)
    (h.trans_lt Nat.lt_two_pow_self) (-z) (z+z) none none
  have r : 8 ≤ free := by omega
  apply Run.weaken
  · run_call lib.power with_id (by rw [lib.id]; decide) with_room r using (power_run _ _)
    run_math hz
    run_pure
    run_math (word_add bits 2)
    exact Run.seq run (Run.pure (.ret rfl))
  · change 51+(6+(7+(6+(725*(bits+2)+5+8)))) ≤ _
    omega
  all_goals decide

/-- The range hypothesis is exactly that of the fixed-width algorithm.
    Lean integer division rounds down, including for negative dividends. -/
theorem floor_run (lib : Library c.p) (room : 33 ≤ free) (ha : View c m x a) (hb : View c m y b)
    (cap : Cap w u) (ra : Rep u p a A) (rb : Rep u r b B)
    (hp : p ≤ 200) (hr : r ≤ 200) (positive : 0 < B) (small : |A/B| ≤ 2^(32*u)) :
    Returns c free divFn [word w x,word w y,word w (32*u),word w w] m
      (BitVec.ofInt w (A/B)) m (100+725*(32*u+2)) 33 := by
  rw [←ra.div rb cap hp hr positive small]
  have := cap.bits
  exact div_run lib (by have : w < modulus w := Nat.lt_two_pow_self; omega) room ha hb (by omega)

end NormANN.Source.Arithmetic
