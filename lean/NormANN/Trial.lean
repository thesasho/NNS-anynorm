import NormANN.Support
namespace NormANN
noncomputable section
namespace GridTrial

variable {J K : Vec d → ℝ} {δ H h : ℝ} {x z : Vec d} {P : ℕ}

structure Params (d P : ℕ) (H δ h : ℝ) : Prop where
  dim : 1 ≤ d
  positive : 0 < P
  hd : 0 < δ
  small : δ ≤ 1
  hh : 0 < h
  steps : 2*d*P*h ≤ δ
  count : 16*d*H ≤ P*δ
  slope : 0 ≤ H

def perturb (x : Vec d) (h : ℝ) (j : Fin d → Fin P) : Vec d :=
  WithLp.toLp 2 fun i => x i + h * ((j i).val + 1)

def Accept (K : Vec d → ℝ) (δ h : ℝ) (z : Vec d) :=
  ∀ i, right K z h i - left K z h i ≤ 3*δ/4

def gradient (K : Vec d → ℝ) (h : ℝ) (z : Vec d) : Vec d :=
  WithLp.toLp 2 (right K z h)

def Approx (J K : Vec d → ℝ) (δ h : ℝ) :=
  ∀ y, Box 3 y → |K y - J y| ≤ δ*h/16

theorem Params.span (p : Params d P H δ h) :
    Real.sqrt d * (h * P) ≤ δ ∧ h * P + h ≤ 1 := by
  have hs := p.steps
  have hd : (1:ℝ) ≤ d := by exact_mod_cast p.dim
  have hp : (1:ℝ) ≤ P := by exact_mod_cast p.positive
  have hh := p.hh
  have h1 := mul_le_mul_of_nonneg_right hd (show 0 ≤ h * P by positivity)
  have h2 := mul_le_mul_of_nonneg_right hp hh.le
  have h3 := mul_le_mul_of_nonneg_right (sqrt_dim_le d) (show 0 ≤ h * P by positivity)
  constructor <;> linarith [p.small,p.hd]

theorem Params.locality (p : Params d P H δ h) (hx : Box 2 x)
    (j : Fin d → Fin P) :
    let y := perturb x h j
    ‖y-x‖ ≤ δ ∧ Box 3 y ∧ ∀ i, Box 3 (y + dir i h) ∧ Box 3 (y - dir i h) := by
  let y := perturb x h j
  have hh := p.hh
  have coords (i : Fin d) : 0 ≤ y i - x i ∧ y i - x i ≤ h*P := by
    have ht : ((j i).val:ℝ) + 1 ≤ P := by exact_mod_cast (j i).isLt
    simp only [y,perturb,PiLp.toLp_apply,add_sub_cancel_left]
    exact ⟨by positivity,mul_le_mul_of_nonneg_left ht hh.le⟩
  have cube (i : Fin d) : -3+h ≤ y i ∧ y i ≤ 3-h := by
    obtain ⟨lo,hi⟩ := abs_le.mp (hx i)
    obtain ⟨lo',hi'⟩ := coords i
    constructor <;> linarith [p.span.2,show 0 ≤ h*P by positivity]
  refine ⟨(box_euclidean (by positivity) ?_).trans p.span.1,?_,?_⟩
  · intro i
    rw [PiLp.sub_apply,abs_of_nonneg (coords i).1]; exact (coords i).2
  · intro i; obtain ⟨u,v⟩ := cube i
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro i
    constructor <;> intro k <;> obtain ⟨u,v⟩ := cube k <;>
      simp only [PiLp.add_apply,PiLp.sub_apply,dir_val,abs_le] <;>
      split <;> constructor <;> linarith

theorem slope_error {a a' b b' : ℝ} (hh : 0 < h)
    (ha : |a'-a| ≤ δ*h/16) (hb : |b'-b| ≤ δ*h/16) :
    |(a'-b')/h - (a-b)/h| ≤ δ/8 := by
  rw [← sub_div,abs_div,abs_of_pos hh,div_le_iff₀ hh,abs_le]
  obtain ⟨u,v⟩ := abs_le.mp ha
  obtain ⟨u',v'⟩ := abs_le.mp hb
  constructor <;> linarith

theorem Approx.slopes (acc : Approx J K δ h) (hh : 0 < h) (hz : Box 3 z)
    (neigh : ∀ i, Box 3 (z+dir i h) ∧ Box 3 (z-dir i h)) (i : Fin d) :
    |right K z h i - right J z h i| ≤ δ/8 ∧ |left K z h i - left J z h i| ≤ δ/8 :=
  ⟨slope_error hh (acc _ (neigh i).1) (acc _ hz),
    slope_error hh (acc _ hz) (acc _ (neigh i).2)⟩

theorem certificate (p : Params d P H δ h) (hx : Box 2 x) (hj : Nearby J H)
    (acc : Approx J K δ h) (j : Fin d → Fin P) (ok : Accept K δ h (perturb x h j)) :
    let g := gradient K h (perturb x h j)
    ‖g‖ ≤ H+d ∧ ∀ y, Box 2 y →
      J x + inner ℝ g (y-x) - (2*H+4*d)*δ ≤ J y := by
  let z := perturb x h j
  let g := gradient K h z
  obtain ⟨dist,hz,hn⟩ := p.locality hx j
  obtain ⟨a,ha⟩ := hj z hz
  have hd := p.hd
  have er : ‖g-a‖ ≤ Real.sqrt d * δ := by
    apply box_euclidean hd.le
    intro i
    obtain ⟨u,v⟩ := acc.slopes p.hh hz hn i
    obtain ⟨u₁,u₂⟩ := abs_le.mp u
    obtain ⟨v₁,v₂⟩ := abs_le.mp v
    obtain ⟨la,ra⟩ := ha.slopes p.hh i
    change |right K z h i - a i| ≤ δ
    exact abs_le.mpr ⟨by linarith [ok i],by linarith [ok i]⟩
  have hH := p.slope
  have hδ := p.small
  have hx' : Box 3 x := fun i => (hx i).trans (by norm_num)
  obtain ⟨c,hc⟩ := hj x hx'
  have jxz : J x - J z ≤ H*δ := (hc.diff_le z).trans (mul_le_mul_of_nonneg_left dist hH)
  have ixz : inner ℝ a (z-x) ≤ H*δ :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul ha.norm_le dist (norm_nonneg _) hH))
  refine ⟨?_,?_⟩
  · have h := mul_le_mul_of_nonneg_left hδ (Real.sqrt_nonneg (d:ℝ))
    change ‖g‖ ≤ _
    linarith [sqrt_dim_le d,ha.norm_le,(abs_le.mp (abs_norm_sub_norm_le g a)).2]
  · intro y hy
    have hyx : ‖y-x‖ ≤ Real.sqrt d * 4 := by
      linarith [norm_sub_le y x,box_euclidean (by norm_num) hy,box_euclidean (by norm_num) hx]
    have he := (le_abs_self _).trans ((abs_real_inner_le_norm (g-a) (y-x)).trans
      (mul_le_mul er hyx (norm_nonneg _) (by positivity)))
    rw [show Real.sqrt d * δ * (Real.sqrt d * 4) = 4*d*δ by
      linear_combination 4*δ*Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)] at he
    rw [inner_sub_left] at he
    have hy' := ha.lower y
    change J x + inner ℝ g (y-x) - _ ≤ _
    simp only [inner_sub_right] at he hy' ixz ⊢
    linarith

end GridTrial
end
end NormANN
