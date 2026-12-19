import NormANN.Source.Proof.Stencil

namespace NormANN.Source.Objective
open WordRam RamLang Port Arithmetic Wide
open Distance (PointAt Coords Params tempLive)

set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

variable {c : Context d w} {p x y free u level draw : Nat} {m t : DataMemory w}
    {X Y : Coords d w} {a : Digits w}
variable {v : SmallVec w d} {j : (config u).Draw d} {axis : Nat} {delta : Word w}

theorem decision (f : SmallVec w d → Word w) (v : SmallVec w d) (j : (config u).Draw d) :
    let z := perturbed v j
    (if accepted f z d then some (slope f z) else none) = attempt (word w w) u f v j :=
  (accepted_result f _).trans (Sched.fill_eq _ _ _ _ _)

/-- One complete stencil. The branch flag describes exactly the optional
    result of the word algorithm, and on success the slopes are already in
    the vector consumed by the projection loop. -/
theorem attempt_correct {N : John d} {V : Tuple d × ℤ} {z : Tuple d}
    (lib : Library c.p) (h : Trial c p x y u draw m X Y a (bits w z) j) (room : 120 ≤ free)
    (domain : Domain w u level N c.e.oracle V)
    (hx : ∀ i, Rep u 34 (normalized u X Y i) (V.1 i)) (hd : Rep u 40 a V.2)
    (hz : Box 2 (IntMap.lift (IntMap.U u) z)) :
    let f := table c u level X Y a
    let result := attempt (word w w) u f (bits w z) j
    ∃ t, Returns c free attemptFn [word w p,word w x,word w y,word w level,word w draw] m
      (flag w result.isSome) t (attemptWork d u) 120 (1+2*d) ∧ Keeps m t (live p d) ∧
      (∀ g, result = some g → VectorAt t (p-2*d) g) ∧
      result = (IntMap.tryStep u (IntMap.cost u level c.e.oracle V) z j).map (bits w) := by
  intro f result
  obtain ⟨t,run,slopes,frame⟩ := attempt_run lib h room (valid_stencil domain hx hd hz j)
  refine ⟨t,?_,frame,?_,domain.attempt_eq hx hd hz j⟩
  · have eq : result.isSome = accepted f (perturbed (bits w z) j) d := by
      unfold result
      rw [← decision]
      split <;> simp_all only [Bool.not_eq_true,Option.isSome_none,Option.isSome_some]
    rw [eq]
    exact run
  · intro g hg
    unfold result at hg
    rw [← decision] at hg
    split at hg
    · exact Option.some.inj hg ▸ slopes
    · contradiction

end NormANN.Source.Objective
