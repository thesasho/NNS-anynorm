import NormANN.Source.Proof.Scales
import NormANN.Source.Proof.Includes

namespace NormANN.Source
set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem Includes.solver {p : Port.Program} (h : Includes p Algorithm.solver) (id : p.id = 1) :
    Solver.Library p :=
  ⟨h.base.objective id,h.get 27,h.get 28,h.get 29,h.get 30,h.get 31,h.get 32,h.get 33,h.get 34⟩

end NormANN.Source

namespace NormANN.Source.Solver
open WordRam RamLang Port Arithmetic Wide Objective
open Distance (PointAt Coords Params)

set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

variable {c : Context d w} {p x y free u level draw : Nat} {m t : DataMemory w}
    {X Y : Coords d w} {a : Digits w}
variable {v g acc : SmallVec w d} {z : Tuple d} {N : John d} {V : Tuple d × ℤ}

variable {ω : (config u).Seed d} {r : Thresholds d u} {b : Nat}

theorem finish_run (lib : Library c.p) (room : 14 ≤ free) (hw : 5 < modulus w)
    (ans : Results w d) (r : Thresholds d u) (tmp : Option (Fin (levels d))) :
    Run c free (atStep 21 paintFn.body) (paintState p x y b u ans r (levels d) tmp) m
      (.returned (flag w (positive (word w w) (selected u ans r)))) m 130 14 := by
  have yes := nonnegative_run (m := m) (free := free-6) lib.objective (by omega) (word w w)
    (parity (actual u ans r) (levels d))
  have no := nonnegative_run (m := m) (free := free-6) lib.objective (by omega) (word w w)
    (parity (fallback w u r) (levels d))
  by_cases pass : passed ans (levels d) = true
  · rw [selected,ite_eq_left pass]
    apply Run.weaken
    · apply Run.seq
      · apply Run.branchFalse
        · change Except.ok (flag w (passed ans (levels d)) == 0) = _
          rw [flag_zero hw,pass]; rfl
        exact Run.pure .skip
      invoke_fn lib.nonnegative from_lib lib with_frame 6 using yes
      exact Run.pure (.ret rfl)
    all_goals decide
  · rw [selected,ite_eq_right pass]
    apply Run.weaken
    · apply Run.seq
      · apply Run.branchTrue
        · change Except.ok (flag w (passed ans (levels d)) == 0) = _
          rw [flag_zero hw,Bool.eq_false_iff.mpr pass]; rfl
        exact Run.pure (.primitive (event := none) rfl)
      invoke_fn lib.nonnegative from_lib lib with_frame 6 using no
      exact Run.pure (.ret rfl)
    all_goals decide

theorem color_run (lib : Library c.p) (h : Input c p x y u m X Y a) (room : 170 ≤ free)
    (lev : m (word w (p+6)) = word w (levels d))
    (data : ∀ i : Fin (levels d), Data c p x y u i.val m X Y a N V)
    (seed : Seed p m b u ω r) :
    let ans := results c u X Y a ω
    ∃ t k, Run c free (atStep 1 paintFn.body)
      ([word w p,word w x,word w y,word w b,word w (p+14)].map some ++ List.replicate 27 none)
      m (.returned (flag w (positive (word w w) (selected u ans r)))) t (loopWork d u+360) 170 k ∧
      k ≤ scaleCalls d u*levels d ∧ Keeps m t (fixed p d) := by
  intro ans
  obtain ⟨t,tmp,k,run,bd,keep⟩ := scales_run lib h room data seed
  have done := finish_run (m := t) (p := p) (x := x) (y := y) (b := b) lib
    (free := free) (by omega) h.arena.width ans r tmp
  have start : paintState p x y b u ans r 0 none =
      ([p,x,y,b,p+14,d,p+1,w,p+4,levels d,p+6,u,p+7,rounds u,14*u,stride d u,20*u,span d u,
        thresholds d u b,levels d*span d u,1,1,1,0].map (some ∘ word w) ++ List.replicate 8 none) := by
    unfold paintState
    rw [passed_start]
    rfl
  change Run _ _ _ (paintState p x y b u ans r 0 none) _ _ _ _ _ _ at run
  rw [start] at run
  have pow := power_run (c := c) (free := free-8) (m := m) (word w w) (word w (14*u))
  change Returns _ _ _ _ _ (factor (word w w) u 14) _ _ _ at pow
  rw [(cap_power h.cap (by decide : 14 ≤ 32)).1] at pow
  refine ⟨t,k,?_,bd,keep⟩
  apply Run.weaken
  · run_math (word_add _ _)
    run_read (h.arena.read (x := p+1) (by omega)) eqn h.dim
    run_math (word_add _ _)
    run_read (h.arena.read (x := p+4) (by omega)) eqn h.width
    run_math (word_add _ _)
    run_read (h.arena.read (x := p+6) (by omega)) eqn lev
    run_math (word_add _ _)
    run_read (h.arena.read (x := p+7) (by omega)) eqn h.digits
    run_math (word_mul _ _)
    invoke_fn lib.power from_lib lib with_frame 8 using pow
    iterate 4 run_math (word_mul _ _)
    run_math (word_add _ _)
    iterate 4 run_pure
    exact Run.seq run done
  · run_cost
  · decide
  · simp

end NormANN.Source.Solver
