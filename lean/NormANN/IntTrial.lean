import NormANN.IntObjective
namespace NormANN.IntMap
open GridTrial

def shift (u : ℕ) (x : Tuple d) (j : (config u).Draw d) : Tuple d :=
  fun i => x i*W u^4 + 16*((j i).val+1:ℤ)
def changeAt (y : Tuple d) (i : Fin d) (δ : ℤ) : Tuple d :=
  fun t => y t + if t = i then δ else 0

def ahead (f : Tuple d → ℤ) (y : Tuple d) : Tuple d :=
  fun i => f (changeAt y i 16) - f y
def back (f : Tuple d → ℤ) (y : Tuple d) : Tuple d :=
  fun i => f y - f (changeAt y i (-16))

def tryStep (u : ℕ) (f : Tuple d → ℤ) (x : Tuple d) (j : (config u).Draw d) : Option (Tuple d) :=
  let y := shift u x j
  if ∀ i, ahead f y i - back f y i ≤ 12 then some (ahead f y) else none

theorem shift_eq (u : ℕ) (x : Tuple d) (j : (config u).Draw d) :
    perturb (lift (U u) x) (config u).h j = lift (D u) (shift u x j) := by
  ext i
  simp only [perturb,lift,vec,shift,config,U,D,W,PiLp.toLp_apply,PiLp.smul_apply,smul_eq_mul]
  push_cast
  field_simp

theorem forward_eq (u : ℕ) (y : Tuple d) (i : Fin d) :
    lift (D u) y + dir i (config u).h = lift (D u) (changeAt y i 16) := by
  ext t
  by_cases h : t = i
  · simp [lift,D,W,vec,changeAt,h,config]
    field_simp
  · simp [lift,vec,changeAt,h]

theorem backward_eq (u : ℕ) (y : Tuple d) (i : Fin d) :
    lift (D u) y - dir i (config u).h = lift (D u) (changeAt y i (-16)) := by
  ext t
  by_cases h : t = i
  · simp [lift,D,W,vec,changeAt,h,config]
    field_simp
    ring
  · simp [lift,vec,changeAt,h]

noncomputable def slope (u : ℕ) (g : Tuple d) := ((config u).δ/16) • vec g

theorem trial_eq {u : ℕ} {K : Vec d → ℝ} {f : Tuple d → ℤ}
    (hf : ∀ y, K (lift (D u) y) = ((config u).δ*(config u).h/16)*(f y:ℝ))
    (x : Tuple d) (j : (config u).Draw d) :
    (config u).attempt K (lift (U u) x) j = (tryStep u f x j).map (slope u) := by
  let y := shift u x j
  let c := config u
  have hh : 0 < c.h := by simp only [c,config]; positivity
  have hd : 0 < c.δ := by simp only [c,config]; positivity
  have right_eq (i : Fin d) :
      right K (lift (D u) y) c.h i = c.δ/16 * (ahead f y i:ℝ) := by
    unfold right ahead c
    rw [forward_eq,hf,hf,div_eq_iff (by exact hh.ne')]
    push_cast; ring
  have left_eq (i : Fin d) :
      left K (lift (D u) y) c.h i = c.δ/16 * (back f y i:ℝ) := by
    unfold left back c
    rw [backward_eq,hf,hf,div_eq_iff (by exact hh.ne')]
    push_cast; ring
  have ha : Accept K c.δ c.h (lift (D u) y) ↔ ∀ i, ahead f y i - back f y i ≤ 12 := by
    apply forall_congr'
    intro i
    rw [right_eq,left_eq,← mul_sub,show 3*c.δ/4 = c.δ/16*12 by ring,
        mul_le_mul_iff_right₀ (by positivity : 0 < c.δ/16)]
    norm_cast
  have hg : gradient K c.h (lift (D u) y) = slope u (ahead f y) := by
    ext i; exact right_eq i
  unfold Config.attempt tryStep
  dsimp only
  rw [shift_eq]
  by_cases h : ∀ i, ahead f y i - back f y i ≤ 12
  · rw [ite_eq_left (ha.mpr h),ite_eq_left h,Option.map_some,hg]
  · rw [ite_eq_right (mt ha.mp h),ite_eq_right h,Option.map_none]

end NormANN.IntMap
