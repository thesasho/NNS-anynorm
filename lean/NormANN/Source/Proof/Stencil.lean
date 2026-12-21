import NormANN.Source.Proof.Gaps

namespace NormANN.Source.Objective
open WordRam RamLang Port Arithmetic Wide
open Distance (PointAt Coords Params tempLive)

set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

def attemptWork (d u : Nat) := (2*evalWork d u+306)*d+evalWork d u+200

private def loop := firstLoop (atStep 9 attemptFn.body)

private def state (p x y level draw : Nat) (f : SmallVec w d → Word w) (z : SmallVec w d)
    (i : Nat) (r : Temps w × Temps w × Option (Word w)) : Locals w :=
  let addr := word w
  let (a,b,c) := r
  [addr p,addr x,addr y,addr level,addr draw,addr d,addr (p+1),addr w,addr (p+4),addr (p-2*d),
   addr (2*d),f z,flag w (accepted f z i),addr i].map some ++
   [a.1,a.2.1,a.2.2.1,a.2.2.2,b.1,b.2.1,b.2.2.1,b.2.2.2,c]

private def empty (w : Nat) : Temps w × Temps w × Option (Word w) :=
  ((none,none,none,none),(none,none,none,none),none)

variable {c : Context d w} {p x y free u level draw : Nat} {m t : DataMemory w}
    {X Y : Coords d w} {a : Digits w}
variable {v : SmallVec w d} {j : (config u).Draw d} {axis : Nat} {delta : Word w}

private theorem loop_run (lib : Library c.p) (h : Trial c p x y u draw m X Y a v j)
    (room : 120 ≤ free) (valid : Stencil c u level X Y a (perturbed v j)) :
    let f := table c u level X Y a
    let z := perturbed v j
    let regs := state p x y level draw f z
    ∃ t r, Run c free loop (regs 0 (empty w)) m (.next (regs d r)) t
      ((2*evalWork d u+306)*d+6) 120 (2*d) ∧
      VectorAt t (p-2*d) (slope f z) ∧ Keeps m t (live p d) := by
  intro f z regs
  let inv := fun (i : Nat) (s : DataMemory w) =>
    Keeps m s (live p d) ∧ ∀ k : Fin d, k.val < i → s (word w (p-2*d+k.val)) = slope f z k
  have start : inv 0 m := ⟨Keeps.refl _,fun _ hj => by omega⟩
  have guard : ∀ i, i ≤ d → ∀ r, (loopTest loop).eval (regs i r) =
      .ok (decide (i < d)) := fun _ hi _ => congrArg Except.ok (lt_guard h.arena.dimFit hi)
  have steps := Run.counted (c := c) (free := free) (body := loopBody loop)
    d (2*evalWork d u+300) 120 2 regs inv (empty w) start guard
  have := h.arena.fit
  have := h.arena.protect
  have restrict : ∀ i, live p d i → evalLive p d i := by unfold live evalLive; omega
  have step (i : Fin d) (s : DataMemory w) r (hs : inv i.val s) :
      ∃ t b, Run c free (loopBody loop) (regs i.val r) s
        (.next (regs (i.val+1) b)) t (2*evalWork d u+300) 120 2 ∧ inv (i.val+1) t := by
    have current := h.after hs.1
    obtain ⟨s₁,plus,keep₁⟩ := neighbor_run (free := free-33) lib current (by omega)
      i _ (valid.plus i)
    obtain ⟨s₂,minus,keep₂⟩ := neighbor_run (free := free-33) lib
      (current.after (keep₁.mono restrict)) (by omega) i _ (valid.minus i)
    have keep := keep₁.trans keep₂
    let l := f z - left f z i
    let g := slope f z i - l
    let value := word w 12 - g
    let addr := p-2*d+i.val
    have wr : Writable c (word w addr) := h.arena.write (by unfold addr; omega) (by unfold addr; omega)
    let t := update s₂ (word w addr) (slope f z i)
    have test := nonnegative_run (free := free-6) (m := t) lib (by omega) (word w w) value
    refine ⟨t,((some (right f z i),some (left f z i),some (-word w 16),some (slope f z i)),
      (some (word w addr),some (flag w (testGap f z i)),some value,some g),some l),?_,?_,?_⟩
    · apply Run.weaken
      · invoke_fn lib.evaluateAt from_lib lib with_frame 33 using plus
        run_math (show (0 : Word w) - word w 16 = - word w 16 by simp)
        invoke_fn lib.evaluateAt from_lib lib with_frame 33 using minus
        run_pure
        run_math (word_add _ _)
        run_write wr eqn rfl
        iterate 3 run_pure
        invoke_fn lib.nonnegative from_lib lib with_frame 6 using test
        run_math (accepted_step f z i)
        run_locals
        exact Run.pure (Eval.binary rfl rfl (word_add _ _) rfl)
      · simp only [Compiler.primitive,Compiler.spill,Compiler.arguments,Compiler.atom,
          List.length_append,List.length_nil,List.length_cons]
        simp only [Nat.reduceAdd, Nat.add_zero, Nat.zero_add]
        linarith only [Nat.zero_le (evalWork d u)]
      all_goals decide
    · exact (hs.1.trans (keep.mono restrict)).store (by unfold addr; omega)
        (by unfold live addr; omega)
    · intro k hk
      unfold t addr
      by_cases eq : k = i
      · rw [eq,update_same]
      · have lt : k.val < i.val := by omega
        rw [update_other _ _ _ _ ((word_eq_iff_of_lt (by omega) (by omega)).not.mpr (by omega)),
          keep _ (by omega) (by unfold evalLive; omega),hs.2 k lt]
  obtain ⟨t,r,run,frame,get⟩ := steps step
  exact ⟨t,r,run,fun i => get i i.isLt,frame⟩

theorem attempt_run (lib : Library c.p) (h : Trial c p x y u draw m X Y a v j)
    (room : 120 ≤ free) (valid : Stencil c u level X Y a (perturbed v j)) :
    let f := table c u level X Y a
    let z := perturbed v j
    ∃ t, Returns c free attemptFn [word w p,word w x,word w y,word w level,word w draw] m
      (flag w (accepted f z d)) t (attemptWork d u) 120 (1+2*d) ∧
      VectorAt t (p-2*d) (slope f z) ∧ Keeps m t (live p d) := by
  intro f z
  have := h.arena.fit
  have := h.arena.protect
  obtain ⟨s,centerEval,keep⟩ := center_run (free := free-33) lib h (by omega) valid.center
  have frame := keep.mono (Q := live p d) (by unfold live evalLive; omega)
  obtain ⟨t,r,run,slopes,remaining⟩ := loop_run lib (h.after frame) room valid
  have start : state p x y level draw f z 0 (empty w) =
      ([p,x,y,level,draw,d,p+1,w,p+4,p-2*d,2*d].map (some ∘ word w) ++
       [some (f z),some 1,some 0] ++ List.replicate 9 none) := by
    unfold state
    rw [accepted_start]
    rfl
  change Run _ _ _ (state p x y level draw f z 0 (empty w)) _ _ _ _ _ _ at run
  rw [start] at run
  refine ⟨t,?_,slopes,frame.trans remaining⟩
  apply Run.weaken
  · run_math (word_add _ _)
    run_read (h.arena.read (x := p+1) (by omega)) eqn h.dim
    run_math (word_add _ _)
    run_read (h.arena.read (x := p+4) (by omega)) eqn h.width
    run_math (word_mul _ _)
    run_math (word_sub p (2*d) (by omega) (by omega))
    invoke_fn lib.evaluateAt from_lib lib with_frame 33 using centerEval
    iterate 2 run_pure
    exact Run.seq run (Run.pure (.ret rfl))
  · simp only [Compiler.primitive,Compiler.spill,Compiler.arguments,Compiler.atom,Compiler.epilogue,
      List.length_append,List.length_nil,List.length_cons,attemptWork]
    simp only [Nat.reduceAdd, Nat.add_zero, Nat.zero_add]
    linarith only [Nat.zero_le (evalWork d u), Nat.zero_le d]
  · decide
  · omega

end NormANN.Source.Objective
