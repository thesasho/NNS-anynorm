import NormANN.Source.Proof.Seeds

namespace NormANN.Source.Solver
open WordRam RamLang Port Arithmetic Wide Objective
open Distance (PointAt Coords Params)

set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

abbrev Results (w d : Nat) := Fin (levels d) → Option (SmallVec w d)

def results (c : Context d w) (u : Nat) (X Y : Coords d w) (a : Digits w)
    (ω : (config u).Seed d) : Results w d :=
  fun i => Wide.solveOne (word w w) u i.val c.e.oracle (normalized u X Y) a (ω i)

def passed (ans : Results w d) (k : Nat) :=
  decide (∀ i, i.val < k → (ans i).isSome)

def actual (u : Nat) (ans : Results w d) (r : Thresholds d u) (i : Fin (levels d)) :=
  product (signs u (r i) ((ans i).getD 0))

def fallback (w u : Nat) (r : Thresholds d u) (i : Fin (levels d)) :=
  product (signs u (r i) (0 : SmallVec w d))

theorem passed_step (ans : Results w d) (i : Fin (levels d)) :
    flag w (passed ans i.val) * flag w (ans i).isSome = flag w (passed ans (i.val+1)) := by
  rw [flag_mul]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,passed,decide_eq_true_eq]
  constructor
  · rintro ⟨all,cur⟩ k hk
    by_cases eq : k = i
    · exact eq ▸ cur
    · exact all k (by omega)
  · exact fun h => ⟨fun k hk => h k (by omega),h i (by omega)⟩

theorem passed_start (ans : Results w d) : flag w (passed ans 0) = 1 := by simp [flag,passed]

def selected (u : Nat) (ans : Results w d) (r : Thresholds d u) :=
  if passed ans (levels d) then parity (actual u ans r) (levels d)
  else parity (fallback w u r) (levels d)

variable {c : Context d w} {p x y free u level draw : Nat} {m t : DataMemory w}
    {X Y : Coords d w} {a : Digits w}
variable {v g acc : SmallVec w d} {z : Tuple d} {N : John d} {V : Tuple d × ℤ}

variable {ω : (config u).Seed d} {r : Thresholds d u}

theorem selected_eq (c : Context d w) (u : Nat) (X Y : Coords d w) (a : Digits w)
    (ω : (config u).Seed d) (r : Thresholds d u) :
    let z := Sched.batch (word w w) u c.e.oracle (normalized u X Y) a ω
    selected u (results c u X Y a ω) r =
      product (fun i => product (signs u (r i) (Sched.result z i))) := by
  dsimp only
  rw [(Sched.batch_eq ..).1,selected,parity_eq,parity_eq]
  let ans := results c u X Y a ω
  have ok : passed ans (levels d) = true ↔ ¬ ∃ i, (ans i).isNone := by
    simp [passed,Option.isSome_iff_ne_none]
  change (if passed ans (levels d) then _ else _) =
    product fun i => product (signs u (r i)
      ((if ∃ j, (ans j).isNone then (0 : Fin (levels d) → SmallVec w d)
        else fun j => (ans j).getD 0) i))
  rw [if_congr ok rfl rfl]
  split <;> rename_i h
  · rfl
  · rw [ite_eq_left (not_not.mp h)]; rfl

theorem marks_actual (lib : Library c.p) (h : Input c p x y u m X Y a) (room : 34 ≤ free)
    (ans : Results w d) (i : Fin (levels d)) (cuts : CutsAt p m b u (r i))
    (result : ∀ g, ans i = some g → VectorAt m (p-3*d) g) :
    Returns c free marksFn [word w p,word w b,flag w (ans i).isSome] m
      (actual u ans r i) m (marksWork d) 34 := by
  apply marks_run lib h room cuts
  intro k
  cases eq : ans i with
  | none => simp [flag]
  | some v => simp [flag,result v eq k]

theorem marks_fallback (lib : Library c.p) (h : Input c p x y u m X Y a) (room : 34 ≤ free)
    (i : Fin (levels d)) (cuts : CutsAt p m b u (r i)) :
    Returns c free marksFn [word w p,word w b,0] m
      (fallback w u r i) m (marksWork d) 34 :=
  marks_run lib h room cuts 0 (v := 0) (by intro k; simp)

end NormANN.Source.Solver
