import NormANN.Source.Proof.Counted

namespace NormANN.Source.Port
open WordRam RamLang

/-- Counted loop with data-dependent work and requests. The auxiliary
    state can include the actual values needed to continue the iteration. -/
theorem Run.bounded {c : Context d w} {free : Nat} {m : DataMemory w} {σ : Type}
    {test : Condition} {body : Stmt} (n cost stack calls : Nat)
    (state : Nat → σ → Locals w) (inv : Nat → σ → DataMemory w → Prop) (init : σ)
    (start : inv 0 init m)
    (guard : ∀ i, i ≤ n → ∀ a s, inv i a s → test.eval (state i a) = .ok (decide (i < n)))
    (step : ∀ (i : Fin n) s a, inv i.val a s →
      ∃ t b k, Run c free body (state i.val a) s (.next (state (i.val+1) b)) t cost stack k ∧
        k ≤ calls ∧ inv (i.val+1) b t) :
    ∃ t b k, Run c free (.while test body) (state 0 init) m (.next (state n b)) t
      ((cost+6)*n+6) stack k ∧ k ≤ calls*n ∧ inv n b t := by
  have bound : Compiler.conditionCost test ≤ 4 := by
    cases test with
    | mk op x y => cases x <;> cases y <;> simp [Compiler.conditionCost, Compiler.atom]
  suffices aux : ∀ r i, i+r = n → ∀ a s, inv i a s →
      ∃ t b k, Run c free (.while test body) (state i a) s (.next (state n b)) t
        ((cost+6)*r+6) stack k ∧ k ≤ calls*r ∧ inv n b t from aux n 0 (by omega) init m start
  intro r
  induction r with
  | zero =>
    intro i eq a s h
    rw [Nat.add_zero] at eq
    subst i
    refine ⟨s,a,0,?_,by omega,h⟩
    apply Run.weaken
    · exact Run.pure (.whileFalse (by rw [guard n le_rfl _ _ h]; simp))
    all_goals simp; try omega
  | succ r ih =>
    intro i eq a s h
    have hi : i < n := by omega
    obtain ⟨u,b,k,first,hk,hu⟩ := step ⟨i,hi⟩ s a h
    obtain ⟨t,b',k',rest,hk',ht⟩ := ih (i+1) (by omega) b u hu
    refine ⟨t,b',k+k',?_,by rw [Nat.mul_succ]; omega,ht⟩
    exact (Run.more (test := test) (by rw [guard i hi.le _ _ h,decide_eq_true hi]) first rest).weaken
      (by rw [Nat.mul_succ]; omega) (by simp) rfl

end NormANN.Source.Port
