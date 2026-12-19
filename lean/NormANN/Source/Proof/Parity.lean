import NormANN.Source.Proof.Mark

namespace NormANN.Source.Solver
open WordRam RamLang Port Arithmetic Wide Objective
open Distance (PointAt Coords Params)

set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

def parity (f : Fin n → Word w) (k : Nat) :=
  ((List.finRange n).take k).foldl (fun a i => a*f i) 1

theorem parity_step (f : Fin n → Word w) (i : Fin n) :
    parity f i.val * f i = parity f (i.val+1) := by
  have hi : i.val < (List.finRange n).length := by simp
  conv => rhs; rw [parity,List.take_succ_eq_append_getElem hi,List.foldl_append,List.getElem_finRange]
  rfl

theorem parity_eq (f : Fin n → Word w) : parity f n = product f := by
  have aux (k : Nat) (g : Fin k → Word w) (a : Word w) :
      (List.finRange k).foldl (fun z i => z*g i) a = a*product g := by
    induction k generalizing a with
    | zero => simp [product]
    | succ k ih =>
      rw [List.finRange_succ,List.foldl_cons,List.foldl_map,product]
      exact (ih (fun i => g i.succ) _).trans (BitVec.mul_assoc ..)
  rw [parity,List.take_of_length_le (by simp),aux]
  simp

abbrev Cuts (d u : Nat) := Fin d → Fin ((2^u)^4)

structure CutsAt (p : Nat) (m : DataMemory w) (b u : Nat) (r : Cuts d u) : Prop where
  below : b+d ≤ p-4*d
  get : ∀ i, (m (word w (b+i.val))).toNat % ((2^u)^4) = (r i).val

def signs (u : Nat) (r : Cuts d u) (v : SmallVec w d) :=
  fun i => Wide.mark (word w w) u (v i) (word w (r i).val)

def marksWork (d : Nat) := 436*d+210

private def loop := firstLoop (atStep 15 marksFn.body)

private def state (m : DataMemory w) (p b u : Nat) (sel : Word w) (v : SmallVec w d)
    (r : Cuts d u) (i : Nat) (tmp : Option (Fin d)) : Locals w :=
  let z := word w
  [z p,z b,sel,z d,z (p+1),z w,z (p+4),z u,z (p+7),z (p-3*d),z (3*d),
    factor (z w) u 4,z (4*u),q w u,factor (z w) u 29,z (29*u),parity (signs u r v) i,z i].map some ++
    [tmp.map v,tmp.map (fun k => m (z (p-3*d+k.val))),tmp.map (fun k => z (p-3*d+k.val)),
     tmp.map (fun k => z (r k).val),tmp.map (fun k => m (z (b+k.val))),tmp.map (fun k => z (b+k.val)),
     tmp.map (signs u r v),tmp.map (fun _ => q w u*q w u)]

variable {c : Context d w} {p x y free u level draw : Nat} {m t : DataMemory w}
    {X Y : Coords d w} {a : Digits w}
variable {v g acc : SmallVec w d} {z : Tuple d} {N : John d} {V : Tuple d × ℤ}

theorem marks_run (lib : Library c.p) (h : Input c p x y u m X Y a) (room : 34 ≤ free)
    {r : Cuts d u} (cuts : CutsAt p m b u r) (sel : Word w)
    (hv : ∀ i : Fin d, sel*m (word w (p-3*d+i.val)) = v i) :
    Returns c free marksFn [word w p,word w b,sel] m
      (product (signs u r v)) m (marksWork d) 34 := by
  let regs := state m p b u sel v r
  have guard : ∀ i, i ≤ d → ∀ t, (loopTest loop).eval (regs i t) =
      .ok (decide (i < d)) := fun _ hi _ => congrArg Except.ok (lt_guard h.arena.dimFit hi)
  have steps := Run.counted (c := c) (free := free) (body := loopBody loop)
    d 430 34 0 regs (fun _ s => s = m) none rfl guard
  have := h.arena.fit
  have := h.arena.protect
  have := cuts.below
  have step (i : Fin d) (s : DataMemory w) t (eq : s = m) :
      ∃ out k, Run c free (loopBody loop) (regs i.val t) s
        (.next (regs (i.val+1) k)) out 430 34 ∧ out = m := by
    subst s
    have mask : unsignedMod (m (word w (b+i.val))) (factor (word w w) u 4) = word w (r i).val := by
      obtain ⟨he,fit⟩ := cap_power h.cap (by decide : 4 ≤ 32)
      rw [he,unsignedMod,word_toNat_of_lt fit,cuts.get]
    have calcMark := mark_run (m := m) (free := free-20) lib h.arena.width (by omega) u
      (v i) (word w (r i).val)
    refine ⟨m,some i,?_,rfl⟩
    apply Run.weaken
    · run_math (word_add _ _)
      run_read (h.arena.read (x := p-3*d+i.val) (by omega)) eqn rfl
      run_math (hv i)
      run_math (word_add _ _)
      run_read (h.arena.read (x := b+i.val) (by omega)) eqn rfl
      run_math mask
      run_pure
      invoke_fn lib.markFn from_lib lib with_frame 20 using calcMark
      run_math (parity_step (signs u r v) i)
      run_locals
      exact Run.pure (Eval.binary rfl rfl (word_add _ _) rfl)
    all_goals decide
  obtain ⟨_,t,run,rfl⟩ := steps step
  rw [←parity_eq]
  apply Run.weaken
  · run_math (word_add _ _)
    run_read (h.arena.read (x := p+1) (by omega)) eqn h.dim
    run_math (word_add _ _)
    run_read (h.arena.read (x := p+4) (by omega)) eqn h.width
    run_math (word_add _ _)
    run_read (h.arena.read (x := p+7) (by omega)) eqn h.digits
    run_math (word_mul _ _)
    run_math (word_sub p (3*d) (by omega) (by omega))
    run_math (word_mul _ _)
    invoke_fn lib.power from_lib lib with_frame 8 using (power_run _ _)
    run_math (word_mul _ _)
    invoke_fn lib.power from_lib lib with_frame 8 using (power_run _ _)
    iterate 3 run_pure
    exact Run.seq run (Run.pure (.ret rfl))
  · unfold marksWork
    run_cost
  · decide
  · simp

end NormANN.Source.Solver
