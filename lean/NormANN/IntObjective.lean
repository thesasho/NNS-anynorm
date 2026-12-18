import NormANN.Reduction
namespace NormANN.IntMap
open GridTrial

def W (u : ℕ) : ℤ := 2^u
def D (u : ℕ) := 16*(W u)^19
def U (u : ℕ) := 16*(W u)^15
def Q (u : ℕ) := 16*(W u)^29

def argument (u l : ℕ) (v : Tuple d × ℤ) (y : Tuple d) : Tuple d :=
  fun i => W u^31 * (D u*v.1 i - v.2*2^l*y i) / (v.2 * D u)

def square (y : Tuple d) : ℤ := ∑ i, y i ^ 2

def cost (u l : ℕ) (a : Tuple d → ℤ) (v : Tuple d × ℤ) (y : Tuple d) : ℤ :=
  (512*W u^7 * a (argument u l v y) + square y + 16*W u^12) / (32*W u^12)

noncomputable def lift (q : ℤ) (z : Tuple d) := (q:ℝ)⁻¹ • vec z

theorem floor_div {q : ℤ} (x : ℤ) (hq : 0 < q) : ⌊(x:ℝ)/(q:ℝ)⌋ = x / q := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  rw [Int.floor_eq_iff,le_div_iff₀ hp,div_lt_iff₀ hp]
  exact ⟨by exact_mod_cast Int.ediv_mul_le x hq.ne',by exact_mod_cast Int.lt_ediv_add_one_mul_self x hq⟩

theorem square_eq (q : ℤ) (y : Tuple d) : ‖lift q y‖^2 = (square y:ℝ) / q^2 := by
  rw [lift,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,inv_mul_eq_div,
    EuclideanSpace.norm_sq_eq]
  simp [vec,square,Real.norm_eq_abs]

theorem pow_cast (u v : ℕ) : (2:ℝ)^(v*u) = ((W u:ℤ):ℝ)^v := by
  rw [mul_comm,pow_mul]; simp [W]

theorem arg_eq (u l : ℕ) {v : Tuple d × ℤ} (hv : 0 < v.2) (y : Tuple d) :
    coords (config u).b (config u).A (rationalVec v - (2^l:ℝ) • lift (D u) y) =
      argument u l v y := by
  funext i
  have hp : (0:ℝ) < v.2 := by exact_mod_cast hv
  unfold argument
  rw [← floor_div _ (show 0 < v.2 * D u by unfold D W; positivity)]
  unfold coords
  congr 1
  simp only [config,rationalVec,lift,vec,PiLp.sub_apply,PiLp.smul_apply,
    PiLp.toLp_apply,smul_eq_mul,D]
  push_cast
  rw [pow_cast u 32]
  simp only [W,Int.cast_pow,Int.cast_ofNat]
  field_simp

theorem cost_eq (u l : ℕ) (a : Tuple d → ℤ) {v : Tuple d × ℤ} (hv : 0 < v.2) (y : Tuple d) :
    computed a (config u).b (config u).A (config u).δ (config u).h
      (2^l) (rationalVec v) (lift (D u) y) =
    ((config u).δ*(config u).h/16) * (cost u l a v y:ℝ) := by
  unfold computed snap cost
  rw [arg_eq u l hv,square_eq,
    ← floor_div _ (by unfold W; positivity : 0 < 32*W u^12)]
  congr 3
  simp only [config,D]
  push_cast
  rw [pow_cast u 32]
  simp only [W,Int.cast_pow,Int.cast_ofNat]
  field_simp
  ring

end NormANN.IntMap
