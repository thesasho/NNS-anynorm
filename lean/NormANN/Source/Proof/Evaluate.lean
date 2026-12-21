import NormANN.Source.Proof.ObjectiveBuffer

namespace NormANN.Source.Objective
open WordRam RamLang Port Arithmetic Wide
open Distance (PointAt Coords Params tempLive)

set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

def evalWork (d u : Nat) := bufferWork d u + 1200

variable {c : Context d w} {p x y free u level draw : Nat} {m t : DataMemory w}
    {X Y : Coords d w} {a : Digits w}
variable {v : SmallVec w d} {j : (config u).Draw d} {axis : Nat} {delta : Word w}

theorem eval_run (lib : Library c.p) (h : Trial c p x y u draw m X Y a v j)
    (room : 87 ≤ free) (ha : axis ≤ d)
    (valid : ok c u level X Y a (shifted v j axis delta)) :
    ∃ t, Returns c free evaluateAt [word w p,word w x,word w y,word w level,word w draw,
      word w axis,delta] m (table c u level X Y a (shifted v j axis delta)) t
      (evalWork d u) 87 1 ∧ Keeps m t (evalLive p d) := by
  have := h.arena.fit
  have := h.arena.protect
  have o := h.arena.out 19 (by decide)
  let s := save (p+19) (scale (multiplier w u) a) m
  have keep : Keeps m s (evalLive p d) := (Keeps.refl m).save o (by unfold evalLive; omega)
  have h₁ := h.after (keep.mono (by unfold live evalLive; omega))
  obtain ⟨t,r,run,mem,frame⟩ := buffer_run (free := free) lib h₁ room (saved o) level ha delta
  obtain ⟨port,eq⟩ := h.arena.port h.bits valid mem
  let z := shifted v j axis delta
  let value := Wide.port c.e.oracle (Wide.args (word w w) u level (normalized u X Y) a z)
  have reply := reply_run (m := t) (free := free-18) lib h.arena.width (by omega) u value (squares z d)
  have he : convert u value (squares z d) = table c u level X Y a z := by rw [squares_eq]; rfl
  rw [he] at reply
  refine ⟨t,?_,keep.trans (frame.mono (by unfold Distance.gridLive tempLive evalLive; omega))⟩
  apply Run.weaken
  · run_math (word_add _ _)
    run_read (h.arena.read (x := p+1) (by omega)) eqn h.dim
    run_math (word_add _ _)
    run_read (h.arena.read (x := p+4) (by omega)) eqn h.width
    run_math (word_add _ _)
    run_read (h.arena.read (x := p+7) (by omega)) eqn h.digits
    iterate 3 run_math (word_add _ _)
    run_math (word_mul _ _)
    run_math (word_sub p (4*d) (by omega) (by omega))
    run_math (word_sub p d (by omega) (by omega))
    run_math (word_mul _ _)
    invoke_fn lib.power from_lib lib with_frame 8 using (power_run _ _)
    run_pure
    invoke_fn lib.linear from_lib lib with_frame 16 using
      (scale_run (multiplier w u) h.arena.width o h.den (.inr (.inr le_rfl)))
    iterate 2 run_pure
    apply Run.seq
    · exact run
    run_locals
    apply Run.seq
    · exact Run.norm lib.id rfl (by omega) port eq rfl
    invoke_fn lib.objectiveReply from_lib lib with_frame 18 using reply
    exact Run.pure (.ret rfl)
  · simp only [Compiler.primitive,Compiler.spill,Compiler.arguments,Compiler.atom,Compiler.epilogue,
      List.length_append,List.length_nil,List.length_cons,normBodyWork,evalWork]
    simp only [Nat.reduceAdd, Nat.add_zero, Nat.zero_add]
    linarith only [Nat.zero_le d, Nat.zero_le u]
  all_goals decide

def perturbed (v : SmallVec w d) (j : (config u).Draw d) := perturbWords (word w w) u v j

theorem center_run (lib : Library c.p) (h : Trial c p x y u draw m X Y a v j)
    (room : 87 ≤ free) (valid : ok c u level X Y a (perturbed v j)) :
    ∃ t, Returns c free evaluateAt [word w p,word w x,word w y,word w level,word w draw,
      word w d,0] m (table c u level X Y a (perturbed v j)) t
      (evalWork d u) 87 1 ∧ Keeps m t (evalLive p d) := by
  simpa only [shifted,center] using! eval_run (free := free) (level := level) (delta := 0)
    lib h room le_rfl (by rw [shifted,center]; exact valid)

theorem neighbor_run (lib : Library c.p) (h : Trial c p x y u draw m X Y a v j)
    (room : 87 ≤ free) (i : Fin d) (delta : Word w)
    (valid : ok c u level X Y a (bump (perturbed v j) i delta)) :
    ∃ t, Returns c free evaluateAt [word w p,word w x,word w y,word w level,word w draw,
      word w i.val,delta] m (table c u level X Y a (bump (perturbed v j) i delta)) t
      (evalWork d u) 87 1 ∧ Keeps m t (evalLive p d) := by
  simpa only [shifted,neighbor] using! eval_run (free := free) (level := level) (delta := delta)
    lib h room i.isLt.le (by rw [shifted,neighbor]; exact valid)

end NormANN.Source.Objective
