import NormANN.Gaps
namespace NormANN.GridTrial
noncomputable section

def snap (m x : ℝ) := m * (⌊x/m + 1/2⌋ : ℤ)

theorem snap_error (x : ℝ) (hm : 0 < m) : |snap m x - x| ≤ m/2 := by
  have lo := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (x/m+1/2)) hm
  have hi := mul_le_mul_of_nonneg_left (Int.floor_le (x/m+1/2)) hm.le
  rw [mul_add,mul_div_cancel₀ _ hm.ne'] at lo
  rw [mul_add,mul_div_cancel₀ _ hm.ne'] at hi
  unfold snap
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def coords (b : ℕ) (A : ℝ) (u : Vec d) : Tuple d :=
  fun i => ⌊2^b * u i / A⌋

theorem coords_valid {u : Vec d} {A : ℝ} (hp : 0 < A) (hu : Box A u) (b : ℕ) :
    InBox b (coords b A u) := by
  intro i
  have h : |(2:ℝ)^b * u i / A| ≤ 2^b := by
    rw [abs_div,abs_of_pos hp,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^b),div_le_iff₀ hp]
    exact mul_le_mul_of_nonneg_left (hu i) (by positivity)
  unfold coords
  apply abs_le.mpr
  constructor
  · rw [Int.le_floor]
    push_cast
    exact (abs_le.mp h).1
  · have ht : 2^b*u i/A ≤ (↑((2:ℤ)^b):ℝ) := by push_cast; exact (abs_le.mp h).2
    exact (Int.floor_le_floor ht).trans (Int.floor_intCast _).le

theorem sampled_error {N : John d} {a : Tuple d → ℤ} (ha : Accurate N b a)
    {A : ℝ} (hp : 0 < A) {u : Vec d} (hu : Box A u) :
    |A * a (coords b A u) / 2^b - N u| ≤ A*(d+1) / 2^b := by
  have he : ‖A • vec (coords b A u) - (2:ℝ)^b • u‖ ≤ Real.sqrt d * A := by
    apply box_euclidean hp.le
    intro i
    have h₁ := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (2^b*u i/A))
    have h₂ := (le_div_iff₀ hp).mp (Int.floor_le (2^b*u i/A))
    simp only [coords,PiLp.sub_apply,PiLp.smul_apply,vec,PiLp.toLp_apply,smul_eq_mul]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have e := (N.lipschitz _ _).trans ((N.upper _).trans (he.trans
    (mul_le_mul_of_nonneg_right (sqrt_dim_le d) hp.le)))
  rw [N.smul,N.smul,abs_of_pos hp,abs_of_pos (by positivity : (0:ℝ) < 2^b)] at e
  have h := ha _ (coords_valid hp hu b)
  have h' := mul_le_mul_of_nonneg_left h hp.le
  rw [div_sub' (by positivity : (2:ℝ)^b ≠ 0)]
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^b)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  apply (abs_sub_le _ (A * N (vec (coords b A u))) _).trans
  rw [← mul_sub,abs_mul,abs_of_pos hp]
  linarith

def computed (a : Tuple d → ℤ) (b : ℕ) (A δ h s : ℝ) (v x : Vec d) : ℝ :=
  snap (δ*h/16) (A * a (coords b A (v-s • x)) / 2^b + ‖x‖^2/2)

theorem objective {N : John d} {a : Tuple d → ℤ} (ha : Accurate N b a)
    {A δ h s : ℝ} (hA : 0 < A) (hA' : 13*Real.sqrt d ≤ A)
    (hs : 0 ≤ s) (hs' : s ≤ 4*Real.sqrt d)
    (hd : 0 < δ) (hh : 0 < h) (prec : A*(d+1)/2^b ≤ δ*h/32)
    {v : Vec d} (hv : N v ≤ 1) :
    Approx (N.J s v) (computed a b A δ h s v) δ h := by
  intro x hx
  have hc : Box A (v-s • x) := by
    intro i
    have vn := (PiLp.norm_apply_le v i).trans ((N.lower _).trans
      (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _)))
    rw [Real.norm_eq_abs] at vn
    rw [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg hs]
    linarith [mul_le_mul_of_nonneg_left (hx i) hs]
  have he := (sampled_error ha hA hc).trans prec
  unfold computed John.J
  apply (abs_sub_le _ (A * a (coords b A (v-s • x)) / 2^b + ‖x‖^2/2) _).trans
  rw [add_sub_add_right_eq_sub]
  linarith [snap_error (A * a (coords b A (v-s • x)) / 2^b + ‖x‖^2/2)
    (show 0 < δ*h/16 by positivity)]

end
end NormANN.GridTrial
