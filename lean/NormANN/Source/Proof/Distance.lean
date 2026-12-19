import NormANN.Source.Proof.Measure

namespace NormANN.Source.Distance
open WordRam RamLang Port Arithmetic Wide

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {c : Context d w} {p x y free : Nat} {m t : DataMemory w}
    {X Y : Coords d w} {a : Digits w}

def work (d u : Nat) := measureWork d u + 1300

theorem work_le (hd : 1 ≤ d) : work d u ≤ 36000*d*(u+1) := by
  unfold work measureWork fillWork
  nlinarith

theorem check_run (lib : Library c.p) (h : Arena c p) (room : 107 ≤ free)
    (hx : PointAt p m x X) (hy : PointAt p m y Y) (hp : Params d u B R p m)
    (bits : c.e.bits = 32*u) (hb : 32*u+2 ≤ w) (valid : GridOK c u B R X Y) (a : Word w) :
    ∃ t, Returns c free checkFn [word w p,word w x,word w y,a] m
      (flag w (Wide.test (word w w) (word w B) (word w R) u c.e.oracle
        (difference (word w w) X Y) a)) t (work d u) 107 1 ∧ Keeps m t (live p d) := by
  obtain ⟨s,run,dist,base,frame⟩ := measure_run (free := free-30) lib h (by omega)
    hx hy hp bits hb valid
  have := h.fit
  have o := h.out 19 (by decide)
  let t := save (p+19) (scale a (Wide.anchor (word w w) (word w B) (word w R) u)) s
  have scaled : View c t (p+19) (scale a (Wide.anchor (word w w) (word w B) (word w R) u)) := saved o
  have cmp := compare_run (free := free-19) lib.arith h.width (by omega) scaled
    (dist.after o (by omega))
  have keep : Keeps m t (live p d) := frame.save o (by unfold live; omega)
  refine ⟨t,?_,keep⟩
  apply Run.weaken
  · invoke_fn lib.measureFn from_lib lib with_frame 30 using run
    run_math (word_add _ _)
    invoke_fn lib.linear from_lib lib with_frame 16 using (scale_run a h.width o base (.inl rfl))
    run_math (word_add _ _)
    run_read (h.read (x := p+4) (by omega)) eqn
      ((keep _ (by omega) (by unfold live; omega)).trans hp.width)
    invoke_fn lib.ge from_lib lib with_frame 19 using cmp
    exact Run.pure (.ret rfl)
  · change 22+measureWork d u+(6+(429+(6+(5+(675+8))))) ≤ _
    unfold work
    omega
  all_goals decide

theorem normalize_run (lib : Library c.p) (h : Arena c p) (room : 107 ≤ free)
    (hx : PointAt p m x X) (hy : PointAt p m y Y) (hp : Params d u B R p m)
    (bits : c.e.bits = 32*u) (hb : 32*u+2 ≤ w) (valid : GridOK c u B R X Y) :
    ∃ t, Returns c free normalizeFn [word w p,word w x,word w y] m
      (word w (p+14)) t (work d u) 107 1 ∧
      View c t (p+14) (Wide.normal (word w w) (word w B) (word w R) u c.e.oracle
        (difference (word w w) X Y)) ∧ Keeps m t (live p d) := by
  obtain ⟨s,run,dist,base,frame⟩ := measure_run (free := free-30) lib h (by omega)
    hx hy hp bits hb valid
  have := h.fit
  have o := h.out 14 (by decide)
  have mx := max_run (free := free-9) lib.arith h.width (by omega) o base dist
    (.inr (.inl le_rfl)) (.inl rfl)
  refine ⟨_,?_,saved o,frame.save o (by unfold live; omega)⟩
  apply Run.weaken
  · invoke_fn lib.measureFn from_lib lib with_frame 30 using run
    run_math (word_add _ _)
    run_math (word_add _ _)
    run_read (h.read (x := p+4) (by omega)) eqn
      ((frame _ (by omega) (by unfold live; omega)).trans hp.width)
    invoke_fn lib.maxFn from_lib lib with_frame 9 using mx
    exact Run.pure (.ret rfl)
  · change 22+measureWork d u+(6+(6+(5+(1176+8)))) ≤ _
    unfold work
    omega
  all_goals decide

def coords (w : Nat) (z : Tuple d) : Coords d w := fun i => encoded w (z i)

structure Legal (c : Context d w) (N : John d) (u B R : Nat) : Prop where
  cap : Cap w u
  bits : c.e.bits = 32*u
  dim : (d:ℤ) ≤ IntMap.W u
  bw : B ≤ w
  radius : |(R:ℤ)| ≤ IntMap.W u^5
  positive : 0 < R
  accurate : Accurate N (32*u) c.e.oracle

variable {N : John d} {z q : Tuple d}
theorem Legal.grid (h : Legal c N u B R) (hz : InBox (2*B) z) (hq : InBox (2*B) q) :
    GridOK c u B R (coords w z) (coords w q) :=
  (Wide.distance h.cap h.accurate h.dim (diff_eq h.cap h.bw hz hq) h.bw h.radius h.positive).1

theorem check_correct (lib : Library c.p) (h : Arena c p) (room : 107 ≤ free)
    (hx : PointAt p m x (coords w z)) (hy : PointAt p m y (coords w q)) (hp : Params d u B R p m)
    (ok : Legal c N u B R) (hz : InBox (2*B) z) (hq : InBox (2*B) q) (ha : a' ≤ 5) :
    ∃ t b, Returns c free checkFn [word w p,word w x,word w y,word w a'] m (flag w b)
      t (work d u) 107 1 ∧ Keeps m t (live p d) ∧
      (b = true ↔ estimate c.e.oracle (32*u) B R (z-q) ≤ a'*(R:ℝ)) := by
  obtain ⟨t,run,frame⟩ := check_run (free := free) lib h room hx hy hp ok.bits
    (by have := ok.cap.bits; omega) (ok.grid hz hq) (word w a')
  exact ⟨t,_,run,frame,test_eq ok.cap ok.accurate ok.dim (diff_eq ok.cap ok.bw hz hq)
    ok.bw ok.radius ok.positive ha⟩

theorem normalize_correct (lib : Library c.p) (h : Arena c p) (room : 107 ≤ free)
    (hx : PointAt p m x (coords w z)) (hy : PointAt p m y (coords w q)) (hp : Params d u B R p m)
    (ok : Legal c N u B R) (hz : InBox (2*B) z) (hq : InBox (2*B) q) :
    ∃ t a, Returns c free normalizeFn [word w p,word w x,word w y] m (word w (p+14))
      t (work d u) 107 1 ∧ Keeps m t (live p d) ∧ View c t (p+14) a ∧
      Rep u 40 a (NormANN.normalize c.e.oracle (32*u) B R (z-q)).2 := by
  obtain ⟨t,run,view,frame⟩ := normalize_run (free := free) lib h room hx hy hp ok.bits
    (by have := ok.cap.bits; omega) (ok.grid hz hq)
  exact ⟨t,_,run,frame,view,normal_eq ok.cap ok.accurate ok.dim (diff_eq ok.cap ok.bw hz hq)
    ok.bw ok.radius ok.positive⟩

end NormANN.Source.Distance
