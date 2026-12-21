import NormANN.Source.Proof.Advance

namespace NormANN.Source.Solver
open WordRam RamLang Port Arithmetic Wide Objective
open Distance (PointAt Coords Params)

set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

def iterationWork (d u : Nat) := retryWork d u + advanceWork d + 90
def scaleWork (d u : Nat) := clearWork d + 50 + iterationWork d u * rounds u
def scaleCalls (d u : Nat) := (1+2*d)*(20*u)*rounds u

private def state (p x y level draw d w u n : Nat) (r s : Option (Word w)) : Locals w :=
  [p,x,y,level,draw,n,stride d u,0].map (some ∘ word w) ++ [r,s]

private def loop := atStep 1 solveFn.body
private def test : Condition := ⟨.ne,.local 5,.literal 0⟩

def Solved (t : DataMemory w) (p : Nat) (acc : SmallVec w d) (out : Option (SmallVec w d)) :=
  ∀ g, out = some g → VectorAt t (p-3*d) (acc+g)

variable {c : Context d w} {p x y free u level draw : Nat} {m t : DataMemory w}
    {X Y : Coords d w} {a : Digits w}
variable {v g acc : SmallVec w d} {z : Tuple d} {N : John d} {V : Tuple d × ℤ}

private theorem solve_loop (lib : Library c.p) (h : Data c p x y u level m X Y a N V)
    (room : 158 ≤ free) (hz : Box 2 (IntMap.lift (IntMap.U u) z))
    (hv : VectorAt m (p-4*d) (bits w z)) (ha : VectorAt m (p-3*d) acc)
    {ω : Fin n → (config u).Block d} (tape : Tape p m draw u ω)
    (hn : n < modulus w) (r s : Option (Word w)) :
    let result := Wide.iterate (word w w) u (table c u level X Y a) n (bits w z) ω
    ∃ t count, Run c free loop (state p x y level draw d w u n r s) m
      (.returned (flag w result.isSome)) t (iterationWork d u*n+14) 158 count ∧
      count ≤ (1+2*d)*(20*u)*n ∧ Keeps m t (fixed p d) ∧ Solved t p acc result := by
  induction n generalizing m z r s draw acc with
  | zero =>
    refine ⟨m,0,?_,by omega,Keeps.refl _,?_⟩
    · apply Run.weaken
      · apply Run.seq
        · exact Run.pure (.whileFalse (by change Except.ok (word w 0 != word w 0) = _; simp))
        exact Run.pure (.ret rfl)
      all_goals simp [Compiler.conditionCost,Compiler.atom,Compiler.epilogue]
    · intro g he
      cases he
      intro i
      rw [ha]
      exact (BitVec.add_zero _).symm
  | succ n ih =>
    have := h.arena.fit
    have := h.arena.protect
    have first : Draws p m draw u (ω 0) := by simpa using! tape 0
    obtain ⟨s₁,k,retry,bd,frame,slopes⟩ := retry_run (free := free-13) lib h (by omega) hz hv first
    have fixed₁ := frame.mono (Q := fixed p d) (by unfold live fixed; omega)
    have guard : test.eval (state p x y level draw d w u (n+1) r s) = .ok true :=
      congrArg Except.ok (nonzero hn)
    let f := table c u level X Y a
    dsimp only
    rw [Wide.iterate]
    cases eq : firstSome (attempt (word w w) u f (bits w z)) (20*u) (ω 0) with
    | none =>
      unfold f at eq
      rw [eq] at retry
      rw [Wide.advance,eq]
      refine ⟨s₁,k,?_,by rw [Nat.mul_succ]; omega,fixed₁,fun _ he => by cases he⟩
      apply Run.weaken
      · run_stop
        apply Run.exit guard
        · invoke_fn lib.retryFn from_lib lib with_frame 13 using retry
          run_stop
          apply Run.branchTrue
          · change Except.ok ((0 : Word w) == 0) = _
            simp
          exact Run.pure (.ret rfl)
        · trivial
      · rw [Nat.mul_succ]
        unfold iterationWork test
        run_cost
      · decide
      · rfl
    | some g =>
      unfold f at eq
      rw [eq] at retry
      have nextEq := h.domain.advance_eq h.num h.denom hz (ω 0)
      change Wide.advance (word w w) u (table c u level X Y a) (bits w z) (ω 0) = _ at nextEq
      rw [Wide.advance,eq,Option.map_some] at nextEq
      obtain ⟨z',hs,proj⟩ := Option.map_eq_some_iff.mp nextEq.symm
      have box := step_box hs
      have raw := hv.after frame (by unfold live; omega) (by omega)
      have sum := ha.after frame (by unfold live; omega) (by omega)
      obtain ⟨s₂,step,keep,vec,acc'⟩ := advance_run (free := free-30) lib
        (h.after fixed₁).toInput (by omega) raw sum (slopes g eq)
      rw [←proj] at vec
      have fixed₂ := fixed₁.trans keep
      have next : Tape p s₂ (draw+stride d u) u (fun i : Fin n => ω i.succ) := by
        intro i
        have read := tape.after fixed₂ (by omega) i.succ
        rw [Fin.val_succ,Nat.mul_succ,
          show draw+(stride d u*i.val+stride d u) = draw+stride d u+stride d u*i.val by omega] at read
        exact read
      obtain ⟨t,k',tail,bd',preserve,solved⟩ :=
        ih (h.after fixed₂) box vec acc' next (by omega) (some 1) (some 0)
      rw [Wide.advance,eq,Option.map_some,←proj,Option.bind_some,Option.isSome_map]
      refine ⟨t,k+k',?_,by rw [Nat.mul_succ]; omega,fixed₂.trans preserve,?_⟩
      · apply Run.weaken
        · apply Run.again guard
          · invoke_fn lib.retryFn from_lib lib with_frame 13 using retry
            apply Run.seq
            · apply Run.branchFalse
              · change Except.ok ((1 : Word w) == 0) = _
                simp [width_ne_zero h.arena.width]
              exact Run.pure .skip
            invoke_fn lib.advanceFn from_lib lib with_frame 30 using step
            run_math (word_add _ _)
            run_locals
            exact Run.pure (Eval.binary rfl rfl (decrement h.arena.width n) rfl)
          · exact tail
        · rw [Nat.mul_succ]
          unfold iterationWork test
          run_cost
        · decide
        · omega
      · intro b hb
        obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp hb
        intro i
        rw [solved q hq i]
        exact BitVec.add_assoc ..

theorem solve_run (lib : Library c.p) (h : Data c p x y u level m X Y a N V)
    (room : 158 ≤ free) {ω : (config u).Tape d} (tape : Tape p m draw u ω) :
    let result := Wide.solveOne (word w w) u level c.e.oracle (normalized u X Y) a ω
    ∃ t count, Returns c free solveFn [word w p,word w x,word w y,word w level,
        word w draw,word w (rounds u),word w (stride d u)] m (flag w result.isSome) t
      (scaleWork d u) 158 count ∧ count ≤ scaleCalls d u ∧ Keeps m t (fixed p d) ∧
      ∀ g, result = some g → VectorAt t (p-3*d) g := by
  have := h.arena.fit
  obtain ⟨s,clear,keep,zero,acc⟩ := clear_run h.toInput (free-12)
  rw [← bits_zero w d] at zero
  have hz : Box 2 (IntMap.lift (IntMap.U u) (0 : Tuple d)) := by intro i; simp
  obtain ⟨t,k,run,bd,frame,out⟩ := solve_loop (n := rounds u) lib (h.after keep) room hz zero acc
    (tape.after keep (by omega)) (cap_power h.cap (by decide : 14 ≤ 32)).2 none none
  rw [bits_zero] at run out
  refine ⟨t,k,?_,bd,keep.trans frame,?_⟩
  · apply Run.weaken
    · invoke_fn lib.clearFn from_lib lib with_frame 12 using clear
      exact run
    · unfold scaleWork
      run_cost
    · decide
    · simp
  · intro g eq i
    rw [out g eq i]
    exact BitVec.zero_add _

end NormANN.Source.Solver
