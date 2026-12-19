import NormANN.Source.Proof.Evaluate

namespace NormANN.Source.Objective
open WordRam RamLang Port Arithmetic Wide
open Distance (PointAt Coords Params tempLive)

set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

structure Stencil (c : Context d w) (u level : Nat) (X Y : Coords d w) (a : Digits w)
    (z : SmallVec w d) : Prop where
  center : ok c u level X Y a z
  plus : ∀ i, ok c u level X Y a (bump z i (word w 16))
  minus : ∀ i, ok c u level X Y a (bump z i (-word w 16))

/-- Validity of all 1 + 2d oracle buffers follows from the solver domain
    and the box invariant at the start of the attempt. -/
theorem valid_stencil {c : Context d w} {N : John d} {X Y : Coords d w} {a : Digits w}
    {V : Tuple d × ℤ} {z : Tuple d} (domain : Domain w u level N c.e.oracle V)
    (hx : ∀ i, Rep u 34 (normalized u X Y i) (V.1 i)) (hd : Rep u 40 a V.2)
    (hz : Box 2 (IntMap.lift (IntMap.U u) z)) (j : (config u).Draw d) :
    Stencil c u level X Y a (perturbed (bits w z) j) := by
  obtain ⟨hc,hs⟩ := domain.stencil hz j
  rw [perturbed,perturb_eq domain.cap]
  refine ⟨(domain.objective_eq hx hd hc).1,?_,?_⟩
  · intro i
    rw [show word w 16 = BitVec.ofInt w 16 by rfl,bump_eq]
    exact (domain.objective_eq hx hd (hs i).1).1
  · intro i
    rw [show -word w 16 = BitVec.ofInt w (-16) by rw [BitVec.ofInt_neg]; rfl,bump_eq]
    exact (domain.objective_eq hx hd (hs i).2).1

variable (f : SmallVec w d → Word w) (z : SmallVec w d)
def right (i : Fin d) := f (bump z i (word w 16))
def left (i : Fin d) := f (bump z i (-word w 16))
def slope (i : Fin d) := right f z i - f z
def testGap (i : Fin d) := gap (word w w) (f z) (right f z i) (left f z i)
def accepted (k : Nat) := decide (∀ i : Fin d, i.val < k → testGap f z i)

theorem flag_mul (a b : Bool) : flag w a * flag w b = flag w (a && b) := by
  cases a <;> cases b <;> simp [flag]

theorem accepted_step (i : Fin d) :
    flag w (accepted f z i.val) * flag w (testGap f z i) = flag w (accepted f z (i.val+1)) := by
  rw [flag_mul]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,accepted,decide_eq_true_eq]
  constructor
  · rintro ⟨all,cur⟩ k hk
    by_cases eq : k = i
    · exact eq ▸ cur
    · exact all k (by omega)
  · exact fun h => ⟨fun k hk => h k (by omega),h i (by omega)⟩

theorem accepted_start : flag w (accepted f z 0) = 1 := by simp [accepted,flag]

theorem accepted_result :
    (if accepted f z d then some (slope f z) else none) =
      Sched.decideStep (word w w) (Sched.fill f z) := by
  simp [accepted,testGap,right,left,Sched.decideStep,Sched.fill]
  rfl

end NormANN.Source.Objective
