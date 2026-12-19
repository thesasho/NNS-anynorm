import NormANN.Source.Proof.Batch
import NormANN.Source.Proof.Bounded

namespace NormANN.Source.Solver
open WordRam RamLang Port Arithmetic Wide Objective
open Distance (PointAt Coords Params)

set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

def levelWork (d u : Nat) := scaleWork d u + 2*marksWork d + 160
def loopWork (d u : Nat) := (levelWork d u+6)*levels d+6

def paintState (p x y b u : Nat) (ans : Results w d) (r : Thresholds d u)
    (i : Nat) (tmp : Option (Fin (levels d))) : Locals w :=
  let z := word w
  [z p,z x,z y,z b,z (p+14),z d,z (p+1),z w,z (p+4),z (levels d),z (p+6),z u,z (p+7),
    z (rounds u),z (14*u),z (stride d u),z (20*u),z (span d u),z (thresholds d u b),
    z (levels d*span d u),parity (actual u ans r) i,parity (fallback w u r) i,
    flag w (passed ans i),z i].map some ++
    [tmp.map (fun j => flag w (ans j).isSome),tmp.map (fun j => z (b+span d u*j.val)),
     tmp.map (fun j => z (span d u*j.val)),tmp.map (fun j => z (thresholds d u b+d*j.val)),
     tmp.map (fun j => z (d*j.val)),tmp.map (actual u ans r),tmp.map (fallback w u r),none]

def paintLoop := firstLoop (atStep 20 paintFn.body)

variable {c : Context d w} {p x y free u level draw : Nat} {m t : DataMemory w}
    {X Y : Coords d w} {a : Digits w}
variable {v g acc : SmallVec w d} {z : Tuple d} {N : John d} {V : Tuple d × ℤ}

variable {ω : (config u).Seed d} {r : Thresholds d u} {b : Nat}

theorem scales_run (lib : Library c.p) (h : Input c p x y u m X Y a) (room : 170 ≤ free)
    (data : ∀ i : Fin (levels d), Data c p x y u i.val m X Y a N V)
    (seed : Seed p m b u ω r) :
    let ans := results c u X Y a ω
    let regs := paintState p x y b u ans r
    ∃ t tmp k, Run c free paintLoop (regs 0 none) m (.next (regs (levels d) tmp)) t
      (loopWork d u) 170 k ∧ k ≤ scaleCalls d u*levels d ∧ Keeps m t (fixed p d) := by
  intro ans regs
  have fit := seed.levels_fit h.arena
  have low : p ≤ modulus w := (Nat.le_add_right ..).trans h.arena.fit
  let inv := fun (_ : Nat) (_ : Option (Fin (levels d))) s => Keeps m s (fixed p d)
  have guard : ∀ i, i ≤ levels d → ∀ tmp s, inv i tmp s →
      (loopTest paintLoop).eval (regs i tmp) = .ok (decide (i < levels d)) :=
    fun _ hi _ _ _ => congrArg Except.ok (lt_guard fit hi)
  have steps := Run.bounded (c := c) (free := free) (body := loopBody paintLoop)
    (levels d) (levelWork d u) 170 (scaleCalls d u) regs inv none (Keeps.refl m) guard
  apply steps
  intro i s tmp keep
  have info := (data i).after keep
  have seeded := seed.after keep low
  obtain ⟨t,k,solve,bd,frame,solved⟩ := solve_run (free := free-12) lib info (by omega)
    (seeded.tape i)
  have cuts := (seeded.after frame low).cuts i
  have current := h.after (keep.trans frame)
  have signs := marks_actual (free := free-28) (r := r) lib current (by omega) ans i cuts solved
  have zero := marks_fallback (free := free-28) (r := r) lib current (by omega) i cuts
  refine ⟨t,some i,k,?_,bd,keep.trans frame⟩
  apply Run.weaken
  · run_math (word_mul _ _)
    run_math (word_add _ _)
    invoke_fn lib.solveFn from_lib lib with_frame 12 using solve
    run_math (word_mul _ _)
    run_math (word_add _ _)
    invoke_fn lib.marksFn from_lib lib with_frame 28 using signs
    run_math (parity_step (actual u ans r) i)
    invoke_fn lib.marksFn from_lib lib with_frame 28 using zero
    run_math (parity_step (fallback w u r) i)
    run_math (passed_step ans i)
    run_locals
    exact Run.pure (Eval.binary rfl rfl (word_add _ _) rfl)
  · unfold levelWork
    run_cost
  · decide
  · omega

end NormANN.Source.Solver
