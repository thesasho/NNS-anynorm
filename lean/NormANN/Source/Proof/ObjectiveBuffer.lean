import NormANN.Source.Proof.Trial

namespace NormANN.Source.Objective
open WordRam RamLang Port Arithmetic Wide
open Distance (PointAt Coords Params tempLive)

set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

abbrev Temps (w : Nat) := Option (Word w) × Option (Word w) × Option (Word w) × Option (Word w)

def evalState (p x y u level draw axis : Nat) (delta : Word w) (z : SmallVec w d)
    (i : Nat) (r : Temps w) : Locals w :=
  let addr := word w
  [addr p,addr x,addr y,addr level,addr draw,addr axis,delta,addr d,addr (p+1),addr w,
    addr (p+4),addr u,addr (p+7),addr (p+14),addr (p+19),addr (p+24),addr (p-4*d),
    addr (4*d),addr (p-d),multiplier w u,factor (addr w) u 19,addr (19*u),addr (p+19),
    squares z i,addr i].map some ++ [r.1,r.2.1,r.2.2.1,r.2.2.2,none,none]

def evalLoop := firstLoop (atStep 18 evaluateAt.body)
def bufferWork (d u : Nat) := (wordWork u+406)*d+6

variable {c : Context d w} {p x y free u level draw : Nat} {m t : DataMemory w}
    {X Y : Coords d w} {a : Digits w}
variable {v : SmallVec w d} {j : (config u).Draw d} {axis : Nat} {delta : Word w}

theorem buffer_run (lib : Library c.p) (h : Trial c p x y u draw m X Y a v j)
    (room : 87 ≤ free) (divisor : View c m (p+19) (scale (multiplier w u) a))
    (level : Nat) (ha : axis ≤ d) (delta : Word w) :
    let z := shifted v j axis delta
    let state := evalState p x y u level draw axis delta z
    ∃ t r, Run c free evalLoop (state 0 (none,none,none,none)) m (.next (state d r)) t
      (bufferWork d u) 87 ∧
      (∀ i : Fin d, t (word w (p-d+i.val)) = Wide.args (word w w) u level (normalized u X Y) a z i) ∧
      Keeps m t (Distance.gridLive p d) := by
  intro z state
  let vals := Wide.args (word w w) u level (normalized u X Y) a z
  let inv := fun (i : Nat) (s : DataMemory w) =>
    Keeps m s (Distance.gridLive p d) ∧ ∀ k : Fin d, k.val < i → s (word w (p-d+k.val)) = vals k
  have start : inv 0 m := ⟨Keeps.refl _,fun _ hj => by omega⟩
  have guard : ∀ i, i ≤ d → ∀ r, (loopTest evalLoop).eval (state i r) =
      .ok (decide (i < d)) := fun _ hi _ => congrArg Except.ok (lt_guard h.arena.dimFit hi)
  have steps := Run.counted (c := c) (free := free) (body := loopBody evalLoop)
    d (wordWork u+400) 87 0 state inv (none,none,none,none) start guard
  have := h.arena.fit
  have := h.arena.protect
  have step (i : Fin d) (s : DataMemory w) r (hs : inv i.val s) :
      ∃ t b, Run c free (loopBody evalLoop) (state i.val r) s
        (.next (state (i.val+1) b)) t (wordWork u+400) 87 0 ∧ inv (i.val+1) t := by
    have current := h.after (hs.1.mono (by unfold live Distance.gridLive tempLive; omega))
    have keepDiv := hs.1.view divisor (by unfold Distance.gridLive tempLive; omega)
    have sampleAtRun := sample_run (free := free-22) lib h.arena (by omega)
      h.cap current.iter current.seed i ha delta
    obtain ⟨mem,compute,preserve⟩ := word_run (free := free-26) lib h.arena (by omega) h.cap
      current.left current.right current.den keepDiv i level z
    have frame := hs.1.trans (preserve.mono fun _ ht => ht.2)
    have wr : Writable c (word w (p-d+i.val)) := h.arena.write (by omega) (by omega)
    refine ⟨update mem (word w (p-d+i.val)) (vals i),
      (some (z i),some (z i*z i),some (word w (p-d+i.val)),some (vals i)),?_,?_,?_⟩
    · apply Run.weaken
      · invoke_fn lib.sampleAt from_lib lib with_frame 22 using sampleAtRun
        run_pure
        run_math (square_step z i)
        run_math (word_add _ _)
        invoke_fn lib.objectiveWord from_lib lib with_frame 26 using compute
        run_write wr eqn rfl
        run_locals
        exact Run.pure (Eval.binary rfl rfl (word_add _ _) rfl)
      · change 258+(7+(7+(7+(54+wordWork u+(5+6))))) ≤ _
        omega
      all_goals decide
    · exact frame.store (by omega) (by unfold Distance.gridLive; omega)
    · intro k hk
      by_cases eq : k = i
      · rw [eq,update_same]
      · have lt : k.val < i.val := by omega
        rw [update_other _ _ _ _ ((word_eq_iff_of_lt (by omega) (by omega)).not.mpr (by omega)),
          preserve _ (by omega) (by unfold tempLive; omega),hs.2 k lt]
  obtain ⟨t,r,run,frame,get⟩ := steps step
  exact ⟨t,r,by simpa only [Nat.zero_mul] using run,fun i => get i i.isLt,frame⟩

end NormANN.Source.Objective
