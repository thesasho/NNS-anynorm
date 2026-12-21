import NormANN.Projection
namespace NormANN
open WordRam Wide IntMap
namespace Wide

def iterate (width : Word w) (u : ℕ) (f : SmallVec w d → Word w) :
    (t : ℕ) → SmallVec w d → (Fin t → (config u).Block d) → Option (SmallVec w d)
  | 0, _, _ => some 0
  | t+1, x, ω => (advance width u f x (ω 0)).bind fun y =>
    (iterate width u f t y (fun i => ω i.succ)).map (x + ·)

theorem bits_add (w : ℕ) (x z : Tuple d) : bits w (x+z) = bits w x + bits w z := by
  funext i; simp [bits,BitVec.ofInt_add]

theorem bits_zero (w d : ℕ) : bits w (0 : Tuple d) = 0 := by
  funext i; simp [bits]

theorem step_box {z t : Tuple d} {f : Tuple d → ℤ} {ω : (config u).Block d}
    (h : IntMap.step u f z ω = some t) : Box 2 (lift (U u) t) := by
  rw [IntMap.step,Option.map_eq_some_iff] at h
  obtain ⟨g,_,rfl⟩ := h
  rw [← update_eq]
  exact Descent.inside _

end Wide

namespace Domain
variable {N : John d} {a : Tuple d → ℤ} {v : Tuple d × ℤ}
    {x : Point w d} {den : Digits w} (h : Domain w u l N a v)
include h

theorem iterate_eq (hx : ∀ i, Rep u 34 (x i) (v.1 i)) (hd : Rep u 40 den v.2)
    (t : ℕ) {z : Tuple d} (hz : Box 2 (lift (U u) z)) (ω : Fin t → (config u).Block d) :
    Wide.iterate (word w w) u (objective (word w w) u l a x den) t (bits w z) ω =
      (IntMap.run u (cost u l a v) t z ω).map (bits w) := by
  induction t generalizing z with
  | zero => simp [Wide.iterate,IntMap.run,bits_zero]
  | succ t ih =>
    rw [Wide.iterate,IntMap.run,h.advance_eq hx hd hz]
    cases he : IntMap.step u (cost u l a v) z (ω 0) with
    | none => rfl
    | some y =>
      simp only [Option.map_some,Option.bind_some,ih (step_box he)]
      cases IntMap.run u (cost u l a v) t y (fun i => ω i.succ) <;> simp [bits_add]

end Domain

namespace Wide

def solveOne (width : Word w) (u l : ℕ) (a : Tuple d → ℤ) (x : Point w d)
    (den : Digits w) (ω : (config u).Tape d) :=
  iterate width u (objective width u l a x den) ((2^u)^14) 0 ω

def allScales (width : Word w) (u : ℕ) (a : Tuple d → ℤ) (x : Point w d)
    (den : Digits w) (ω : (config u).Seed d) : Fin (levels d) → SmallVec w d :=
  let s := fun i : Fin (levels d) => solveOne width u i.val a x den (ω i)
  if ∃ i, (s i).isNone then 0 else fun i => (s i).getD 0

theorem all_eq {N : John d} {a : Tuple d → ℤ} {v : Tuple d × ℤ}
    {x : Point w d} {den : Digits w} (h : ∀ i : Fin (levels d), Domain w u i.val N a v)
    (hx : ∀ i, Rep u 34 (x i) (v.1 i)) (hd : Rep u 40 den v.2) (ω : (config u).Seed d) :
    allScales (word w w) u a x den ω = fun i => bits w (evaluate u a v ω i) := by
  have he (i : Fin (levels d)) :
      solveOne (word w w) u i.val a x den (ω i) =
        (solve u i.val a v (ω i)).map (bits w) := by
    have hz : Box 2 (lift (U u) (0 : Tuple d)) := by intro j; simp
    simpa only [bits_zero] using! (h i).iterate_eq hx hd ((2^u)^14) hz (ω i)
  funext i
  simp only [allScales,evaluate,he,Option.isNone_map]
  split
  · exact (bits_zero _ _).symm
  · exact (show ∀ v : Option (Tuple d), (v.map (bits w)).getD 0 = bits w (v.getD 0) from
      fun v => by cases v <;> simp [bits_zero]) _

end Wide
end NormANN
