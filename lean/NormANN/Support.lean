import NormANN.Grid
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.InnerProductSpace.Dual

namespace NormANN
noncomputable section

theorem sqrt_dim_le (d : ℕ) : Real.sqrt d ≤ d := by
  by_cases h : d = 0
  · simp [h]
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩

def Box (r : ℝ) (x : Vec d) := ∀ i, |x i| ≤ r

structure Supports (J : Vec d → ℝ) (x a : Vec d) (H err : ℝ) : Prop where
  norm_le : ‖a‖ ≤ H
  lower : ∀ y, J x + inner ℝ a (y-x) - err ≤ J y

theorem John.norming (N : John d) (z : Vec d) :
    ∃ a : Vec d, inner ℝ a z = N z ∧ ‖a‖ ≤ 1 ∧ ∀ y, inner ℝ a y ≤ N y := by
  by_cases hz : z = 0
  · subst z; exact ⟨0, by simp, by simp, fun y => by simpa using! N.nonneg y⟩
  let e := LinearEquiv.toSpanNonzeroSingleton ℝ _ z hz
  let p := Submodule.span ℝ ({z} : Set (Vec d))
  let f : p →ₗ[ℝ] ℝ := (N z) • e.symm.toLinearMap
  have eval (t : ℝ) : f (e t) = N z * t := by
    change N z * e.symm (e t) = _
    rw [e.symm_apply_apply]
  have dom (x : p) : f x ≤ N x := by
    obtain ⟨t,rfl⟩ := e.surjective x
    rw [eval]
    change N z * t ≤ N (t • z)
    rw [N.smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (N.nonneg _)
  obtain ⟨g,ge,gl⟩ := exists_extension_of_le_sublinear ⟨p,f⟩ N.val
    (fun c hc y => by rw [N.smul,abs_of_pos hc]) N.add dom
  let a := (InnerProductSpace.toDual ℝ (Vec d)).symm g.toContinuousLinearMap
  have he (y : Vec d) : inner ℝ a y = g y := InnerProductSpace.toDual_symm_apply
  refine ⟨a,?_,?_,fun y => (he y).le.trans (gl y)⟩
  · have hh : g (e 1) = f (e 1) := ge (e 1)
    rw [eval,mul_one] at hh
    rw [he]
    simpa [e,LinearEquiv.toSpanNonzeroSingleton_apply] using! hh
  · have hh := (he a).le.trans ((gl a).trans (N.upper a))
    rw [real_inner_self_eq_norm_sq] at hh
    nlinarith

theorem John.support (N : John d) (v z : Vec d) {s H : ℝ}
    (hs : 0 ≤ s) (bound : ‖z‖ + s ≤ H) :
    ∃ g, Supports (N.J s v) z g H 0 := by
  obtain ⟨a,ht,ha,hl⟩ := N.norming (v-s • z)
  refine ⟨z - s • a, ?_, ?_⟩
  · apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs]
    linarith [mul_le_mul_of_nonneg_left ha hs]
  · intro y
    have h := hl (v-s • y)
    rw [inner_sub_right,real_inner_smul_right] at ht h
    unfold J
    rw [inner_sub_left,real_inner_smul_left,inner_sub_right,inner_sub_right,
      real_inner_self_eq_norm_sq]
    have hn := sq_nonneg ‖z-y‖
    rw [norm_sub_sq_real] at hn
    linarith

theorem Supports.diff_le {J : Vec d → ℝ} {x a : Vec d} {H : ℝ}
    (h : Supports J x a H 0) (y : Vec d) : J x - J y ≤ H * ‖y-x‖ := by
  have ht := (abs_real_inner_le_norm a (y-x)).trans
    (mul_le_mul_of_nonneg_right h.norm_le (norm_nonneg _))
  linarith [(abs_le.mp ht).1, h.lower y]

def Nearby (J : Vec d → ℝ) (H : ℝ) :=
  ∀ z, Box 3 z → ∃ g, Supports J z g H 0

theorem John.nearby (N : John d) (v : Vec d) {s : ℝ} (hs : 0 ≤ s)
    (hs' : s ≤ 4 * Real.sqrt d) : Nearby (N.J s v) (8*d) := by
  intro z hz
  apply N.support v z hs
  linarith [box_euclidean (by norm_num) hz, sqrt_dim_le d, Nat.cast_nonneg (α := ℝ) d]

def dir (i : Fin d) (h : ℝ) : Vec d := EuclideanSpace.single i h
@[simp] theorem dir_val (i j : Fin d) (h : ℝ) :
    dir i h j = if j = i then h else 0 := by simp [dir, PiLp.single_apply]

theorem inner_dir (i : Fin d) (h : ℝ) (a : Vec d) :
    inner ℝ a (dir i h) = h * a i := by
  simp [dir,EuclideanSpace.inner_single_right]

def right (J : Vec d → ℝ) (z : Vec d) (h : ℝ) (i : Fin d) := (J (z+dir i h)-J z)/h
def left (J : Vec d → ℝ) (z : Vec d) (h : ℝ) (i : Fin d) := (J z-J (z-dir i h))/h

theorem Supports.slopes {J : Vec d → ℝ} {H h : ℝ} {z a : Vec d}
    (ha : Supports J z a H 0) (hh : 0 < h) (i : Fin d) :
    left J z h i ≤ a i ∧ a i ≤ right J z h i := by
  have m := ha.lower (z-dir i h)
  have p := ha.lower (z+dir i h)
  rw [show z-dir i h-z = -dir i h by abel,inner_neg_right,inner_dir] at m
  rw [add_sub_cancel_left,inner_dir] at p
  rw [left,right, div_le_iff₀ hh, le_div_iff₀ hh]
  constructor <;> linarith

end
end NormANN
