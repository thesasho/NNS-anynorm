import NormANN.Source.Proof.Clamp

namespace NormANN.Source.Solver
open WordRam RamLang Port Arithmetic Wide Objective
open Distance (PointAt Coords Params)

set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

def clearWork (d : Nat) := 36*d+60

private def loop := firstLoop (atStep 7 clearFn.body)

private def state (p d w i : Nat) (tmp : Option (Word w) × Option (Word w)) : Locals w :=
  [p,d,p+1,p-4*d,4*d,p-3*d,3*d,i].map (some ∘ word w) ++ [tmp.1,tmp.2]

variable {c : Context d w} {p x y free u level draw : Nat} {m t : DataMemory w}
    {X Y : Coords d w} {a : Digits w}
variable {v g acc : SmallVec w d} {z : Tuple d} {N : John d} {V : Tuple d × ℤ}

theorem clear_run (h : Input c p x y u m X Y a) (free : Nat) :
    ∃ t, Returns c free clearFn [word w p] m 0 t (clearWork d) 0 ∧ Keeps m t (fixed p d) ∧
      VectorAt t (p-4*d) (0 : SmallVec w d) ∧ VectorAt t (p-3*d) (0 : SmallVec w d) := by
  let inv := fun i s => Vectors p i m s (0 : SmallVec w d) (0 : SmallVec w d)
  have guard : ∀ i, i ≤ d → ∀ r, (loopTest loop).eval (state p d w i r) =
      .ok (decide (i < d)) := fun _ hi _ => congrArg Except.ok (lt_guard h.arena.dimFit hi)
  have steps := Run.counted (c := c) (free := free) (body := loopBody loop)
    d 30 0 0 (state p d w) inv (none,none) (Vectors.start ..) guard
  have := h.arena.fit
  have := h.arena.protect
  have step (i : Fin d) (s : DataMemory w) r (hs : inv i.val s) :
      ∃ t b, Run c free (loopBody loop) (state p d w i.val r) s
        (.next (state p d w (i.val+1) b)) t 30 0 ∧ inv (i.val+1) t := by
    refine ⟨_,(some (word w (p-3*d+i.val)),some (word w (p-4*d+i.val))),?_,
      Vectors.step h.arena i hs⟩
    apply Run.weaken
    · run_math (word_add _ _)
      run_write (h.arena.write (x := p-3*d+i.val) (by omega) (by omega)) eqn rfl
      run_math (word_add _ _)
      run_write (h.arena.write (x := p-4*d+i.val) (by omega) (by omega)) eqn rfl
      run_locals
      exact Run.pure (Eval.binary rfl rfl (word_add _ _) rfl)
    all_goals decide
  obtain ⟨t,b,run,vec⟩ := steps step
  refine ⟨t,?_,Vectors.done h.arena vec⟩
  apply Run.weaken
  · run_math (word_add _ _)
    run_read (h.arena.read (x := p+1) (by omega)) eqn h.dim
    run_math (word_mul _ _)
    run_math (word_sub p (4*d) (by omega) (by omega))
    run_math (word_mul _ _)
    run_math (word_sub p (3*d) (by omega) (by omega))
    run_pure
    exact Run.seq run (Run.pure (.ret rfl))
  · unfold clearWork
    run_cost
  · decide
  · simp

end NormANN.Source.Solver
