import NormANN.Source.Proof.Arena

namespace NormANN.Source.Port
open WordRam RamLang

/-- The lowering may allocate loop temporaries. Their values on entry
    are arbitrary, and only the invariant survives the end of the loop. -/
theorem Run.counted {c : Context d w} {free : Nat} {m : DataMemory w} {σ : Type}
    {test : Condition} {body : Stmt} (n cost stack count : Nat)
    (state : Nat → σ → Locals w) (inv : Nat → DataMemory w → Prop) (init : σ)
    (start : inv 0 m)
    (guard : ∀ i, i ≤ n → ∀ a, test.eval (state i a) = .ok (decide (i < n)))
    (step : ∀ (i : Fin n) s a, inv i.val s →
      ∃ t b, Run c free body (state i.val a) s (.next (state (i.val+1) b)) t cost stack count ∧
        inv (i.val+1) t) :
    ∃ t b, Run c free (.while test body) (state 0 init) m (.next (state n b)) t
      ((cost+6)*n+6) stack (count*n) ∧ inv n t := by
  have bound : Compiler.conditionCost test ≤ 4 := by
    cases test with
    | mk op x y => cases x <;> cases y <;> simp [Compiler.conditionCost, Compiler.atom]
  suffices aux : ∀ r i, i+r = n → ∀ a s, inv i s →
      ∃ t b, Run c free (.while test body) (state i a) s (.next (state n b)) t
        ((cost+6)*r+6) stack (count*r) ∧ inv n t from aux n 0 (by omega) init m start
  intro r
  induction r with
  | zero =>
    intro i eq a s h
    rw [Nat.add_zero] at eq
    subst i
    refine ⟨s,a,?_,h⟩
    apply Run.weaken
    · exact Run.pure (.whileFalse (by rw [guard n le_rfl]; simp))
    all_goals simp; try omega
  | succ r ih =>
    intro i eq a s h
    have hi : i < n := by omega
    obtain ⟨u,b,first,hu⟩ := step ⟨i,hi⟩ s a h
    obtain ⟨t,b',rest,ht⟩ := ih (i+1) (by omega) b u hu
    refine ⟨t,b',?_,ht⟩
    exact (Run.more (test := test) (by rw [guard i hi.le,decide_eq_true hi]) first rest).weaken
      (by rw [Nat.mul_succ]; omega) (by simp) (by rw [Nat.mul_succ,add_comm])

/-- Peel off initializations, retaining the exact loop body and test. -/
def atStep : Nat → Stmt → Stmt
  | 0, s => s
  | n+1, .seq _ s => atStep n s
  | _, _ => .skip

def firstLoop (s : Stmt) : Stmt := match s with
  | .seq a _ => a
  | a => a

def loopBody (s : Stmt) : Stmt := match s with
  | .while _ a => a
  | _ => .skip

def loopTest (s : Stmt) : Condition := match s with
  | .while test _ => test
  | _ => ⟨.lt,.literal 0,.literal 0⟩

theorem lt_guard {i n : Nat} (hn : n < modulus w) (hi : i ≤ n) :
    Comparison.test .lt (word w i) (word w n) = decide (i < n) := by
  simp only [Comparison.test,word_toNat_of_lt hn,word_toNat_of_lt (hi.trans_lt hn)]

end NormANN.Source.Port
