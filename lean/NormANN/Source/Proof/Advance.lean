import NormANN.Source.Proof.Clear
import NormANN.Source.Proof.Retry

namespace NormANN.Source.Solver
open WordRam RamLang Port Arithmetic Wide Objective
open Distance (PointAt Coords Params)

set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

def advanceWork (d : Nat) := 406*d+170
private def loop := firstLoop (atStep 16 advanceFn.body)

private def state (p u i : Nat) (v acc g : SmallVec w d) (r : Option (Fin d)) : Locals w :=
  let z := word w
  let f := factor (z w) u 15
  [z p,z d,z (p+1),z w,z (p+4),z 32*f,f,z (15*u),z u,z (p+7),
    z (p-4*d),z (4*d),z (p-3*d),z (3*d),z (p-2*d),z (2*d),z i].map some ++
  [r.map v,r.map (fun j => z (p-4*d+j.val)),r.map (fun j => z (p-3*d+j.val)),
   r.map (acc+v),r.map acc,r.map (fun j => z (p-3*d+j.val)),r.map (fun j => z (p-4*d+j.val)),
   r.map (Wide.project (z w) u v g),r.map (v-g),r.map g,r.map (fun j => z (p-2*d+j.val))]

variable {c : Context d w} {p x y free u level draw : Nat} {m t : DataMemory w}
    {X Y : Coords d w} {a : Digits w}
variable {v g acc : SmallVec w d} {z : Tuple d} {N : John d} {V : Tuple d × ℤ}

theorem advance_run (lib : Library c.p) (h : Input c p x y u m X Y a) (room : 24 ≤ free)
    (hv : VectorAt m (p-4*d) v) (ha : VectorAt m (p-3*d) acc) (hg : VectorAt m (p-2*d) g) :
    ∃ t, Returns c free advanceFn [word w p] m 0 t (advanceWork d) 24 ∧ Keeps m t (fixed p d) ∧
      VectorAt t (p-4*d) (Wide.project (word w w) u v g) ∧ VectorAt t (p-3*d) (acc+v) := by
  let regs := fun i r => state p u i v acc g r
  let out := Wide.project (word w w) u v g
  let inv := fun i s => Vectors p i m s out (acc+v)
  have guard : ∀ i, i ≤ d → ∀ r, (loopTest loop).eval (regs i r) =
      .ok (decide (i < d)) := fun _ hi _ => congrArg Except.ok (lt_guard h.arena.dimFit hi)
  have steps := Run.counted (c := c) (free := free) (body := loopBody loop)
    d 400 24 0 regs inv none (Vectors.start ..) guard
  have := h.arena.fit
  have := h.arena.protect
  have step (i : Fin d) (s : DataMemory w) r (hs : inv i.val s) :
      ∃ t b, Run c free (loopBody loop) (regs i.val r) s
        (.next (regs (i.val+1) b)) t 400 24 ∧ inv (i.val+1) t := by
    let s' := WordRam.update s (word w (p-3*d+i.val)) ((acc+v) i)
    have vs : s (word w (p-4*d+i.val)) = v i :=
      (hs.keep _ (by omega) (by unfold updated; omega)).trans (hv i)
    have asum : s (word w (p-3*d+i.val)) = acc i :=
      (hs.keep _ (by omega) (by unfold updated; omega)).trans (ha i)
    have grad : s' (word w (p-2*d+i.val)) = g i := by
      unfold s'
      rw [update_other _ _ _ _ ((word_eq_iff_of_lt (by omega) (by omega)).not.mpr (by omega)),
        hs.keep _ (by omega) (by unfold updated; omega),hg]
    have wr := h.arena.write (x := p-4*d+i.val) (by omega) (by omega)
    have wa := h.arena.write (x := p-3*d+i.val) (by omega) (by omega)
    have project := clamp_run (m := s') (free := free-10) lib h.arena.width (by omega)
      (word w 32 * factor (word w w) u 15) (v i - g i)
    refine ⟨_,some i,?_,Vectors.step h.arena i hs⟩
    apply Run.weaken
    · run_math (word_add _ _)
      run_read wr.1 eqn vs
      iterate 2 run_math (word_add _ _)
      run_read wa.1 eqn asum
      run_pure
      run_write wa eqn rfl
      iterate 2 run_math (word_add _ _)
      run_read (h.arena.read (x := p-2*d+i.val) (by omega)) eqn grad
      run_pure
      invoke_fn lib.clampFn from_lib lib with_frame 10 using project
      run_write wr eqn rfl
      run_locals
      exact Run.pure (Eval.binary rfl rfl (word_add _ _) rfl)
    all_goals decide
  obtain ⟨t,b,run,vec⟩ := steps step
  refine ⟨t,?_,Vectors.done h.arena vec⟩
  apply Run.weaken
  · run_math (word_add _ _)
    run_read (h.arena.read (x := p+1) (by omega)) eqn h.dim
    run_math (word_add _ _)
    run_read (h.arena.read (x := p+4) (by omega)) eqn h.width
    run_math (word_add _ _)
    run_read (h.arena.read (x := p+7) (by omega)) eqn h.digits
    run_math (word_mul _ _)
    invoke_fn lib.power from_lib lib with_frame 8 using (power_run _ _)
    run_pure
    run_math (word_mul _ _)
    run_math (word_sub p (4*d) (by omega) (by omega))
    run_math (word_mul _ _)
    run_math (word_sub p (3*d) (by omega) (by omega))
    run_math (word_mul _ _)
    run_math (word_sub p (2*d) (by omega) (by omega))
    run_pure
    exact Run.seq run (Run.pure (.ret rfl))
  · unfold advanceWork
    run_cost
  · decide
  · simp

end NormANN.Source.Solver
