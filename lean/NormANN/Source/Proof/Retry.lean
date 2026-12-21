import NormANN.Source.Proof.Solver

namespace NormANN.Source.Solver
open WordRam RamLang Port Arithmetic Wide Objective
open Distance (PointAt Coords Params)

set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

def retryCost (d u n : Nat) := (attemptWork d u+70)*n+14
def retryWork (d u : Nat) := retryCost d u (20*u) + 32

private def state (p x y level draw d w u n : Nat) (r : Option (Word w)) : Locals w :=
  [p,x,y,level,draw,d,p+1,n,u,p+7].map (some ∘ word w) ++ [r]

private def loop := atStep 5 retryFn.body
private def test : Condition := ⟨.ne,.local 7,.literal 0⟩

variable {c : Context d w} {p x y free u level draw : Nat} {m t : DataMemory w}
    {X Y : Coords d w} {a : Digits w}
variable {v g acc : SmallVec w d} {z : Tuple d} {N : John d} {V : Tuple d × ℤ}

private theorem loop_run (lib : Library c.p) (h : Data c p x y u level m X Y a N V)
    (room : 145 ≤ free) (hz : Box 2 (IntMap.lift (IntMap.U u) z))
    (hv : VectorAt m (p-4*d) (bits w z)) {ω : Fin n → (config u).Draw d}
    (draws : Draws p m draw u ω) (hn : n < modulus w) (r : Option (Word w)) :
    let result := firstSome (attempt (word w w) u (table c u level X Y a) (bits w z)) n ω
    ∃ t count, Run c free loop (state p x y level draw d w u n r) m
      (.returned (flag w result.isSome)) t (retryCost d u n) 145 count ∧
      count ≤ (1+2*d)*n ∧ Keeps m t (live p d) ∧
      ∀ g, result = some g → VectorAt t (p-2*d) g := by
  induction n generalizing m r draw with
  | zero =>
    refine ⟨m,0,?_,by omega,Keeps.refl _,fun _ he => by cases he⟩
    apply Run.weaken
    · apply Run.seq
      · exact Run.pure (.whileFalse (by change Except.ok (word w 0 != word w 0) = _; simp))
      exact Run.pure (.ret rfl)
    all_goals simp [retryCost,Compiler.conditionCost,Compiler.atom,Compiler.epilogue]
  | succ n ih =>
    have := h.arena.fit
    have := h.arena.protect
    have first : Objective.Trial c p x y u draw m X Y a (bits w z) (ω 0) :=
      ⟨h.toInput,hv,by simpa using! draws 0⟩
    obtain ⟨s,run,frame,slopes,_⟩ := attempt_correct (free := free-25) lib.objective first
      (by omega) h.domain h.num h.denom hz
    have guard : test.eval (state p x y level draw d w u (n+1) r) = .ok true :=
      congrArg Except.ok (nonzero hn)
    dsimp only
    rw [firstSome]
    cases eq : attempt (word w w) u (table c u level X Y a) (bits w z) (ω 0) with
    | some g =>
      rw [eq] at run
      refine ⟨s,1+2*d,?_,by rw [Nat.mul_succ]; omega,frame,?_⟩
      · apply Run.weaken
        · run_stop
          apply Run.exit guard
          · invoke_fn lib.attemptFn from_lib lib with_frame 25 using run
            run_stop
            apply Run.branchTrue
            · change Except.ok ((1 : Word w) == 1) = _
              simp
            exact Run.pure (.ret rfl)
          · trivial
        · unfold retryCost test
          rw [Nat.mul_succ]
          run_cost
        · decide
        · rfl
      · intro g' he
        cases he
        exact slopes g eq
    | none =>
      rw [eq] at run
      have fixedFrame := frame.mono (Q := fixed p d) (by unfold live fixed; omega)
      have next : Draws p s (draw+d) u (fun i : Fin n => ω i.succ) := by
        intro i
        have read := draws.after fixedFrame (by omega) i.succ
        rw [Fin.val_succ,Nat.mul_succ,show draw+(d*i.val+d) = draw+d+d*i.val by omega] at read
        exact read
      have vec := hv.after frame (by unfold live; omega) (by omega)
      obtain ⟨t,count,tail,bound,preserve,out⟩ :=
        ih (h.after fixedFrame) vec next (by omega) (some 0)
      refine ⟨t,1+2*d+count,?_,by rw [Nat.mul_succ]; omega,frame.trans preserve,out⟩
      apply Run.weaken
      · apply Run.again guard
        · invoke_fn lib.attemptFn from_lib lib with_frame 25 using run
          apply Run.seq
          · apply Run.branchFalse
            · change Except.ok ((0 : Word w) == 1) = _
              simp [width_ne_zero h.arena.width]
            exact Run.pure .skip
          run_math (word_add _ _)
          run_locals
          exact Run.pure (Eval.binary rfl rfl (decrement h.arena.width n) rfl)
        · exact tail
      · unfold retryCost test
        rw [Nat.mul_succ]
        run_cost
      · decide
      · rfl

theorem retry_run (lib : Library c.p) (h : Data c p x y u level m X Y a N V)
    (room : 145 ≤ free) (hz : Box 2 (IntMap.lift (IntMap.U u) z))
    (hv : VectorAt m (p-4*d) (bits w z)) {ω : (config u).Block d}
    (draws : Draws p m draw u ω) :
    let result := firstSome (attempt (word w w) u (table c u level X Y a) (bits w z)) (20*u) ω
    ∃ t count, Returns c free retryFn [word w p,word w x,word w y,word w level,word w draw] m
      (flag w result.isSome) t (retryWork d u) 145 count ∧
      count ≤ (1+2*d)*(20*u) ∧ Keeps m t (live p d) ∧
      ∀ g, result = some g → VectorAt t (p-2*d) g := by
  have : 20*u < modulus w := by
    have := h.cap.bits
    have : w < modulus w := Nat.lt_two_pow_self
    omega
  obtain ⟨t,k,run,bd,frame,vec⟩ := loop_run (n := 20*u) lib h room hz hv draws this none
  refine ⟨t,k,?_,bd,frame,vec⟩
  apply Run.weaken
  · run_math (word_add _ _)
    run_read (h.arena.read (x := p+1) (by omega)) eqn h.dim
    run_math (word_add _ _)
    run_read (h.arena.read (x := p+7) (by omega)) eqn h.digits
    run_math (word_mul _ _)
    exact run
  · unfold retryWork
    run_cost
  · decide
  · simp

end NormANN.Source.Solver
