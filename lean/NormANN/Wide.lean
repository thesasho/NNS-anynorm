import NormANN.IntCut
namespace NormANN.Wide

/-- Five signed coefficients with radix r. The coefficients may exceed one radix. -/
abbrev Num := Fin 5 → ℤ
def radix (w : ℕ) : ℤ := 2^(w/2)
def adjust (w : ℕ) : ℤ := 2^(w%2)
def value (r : ℤ) (x : Num) : ℤ :=
  x 0 + r*(x 1 + r*(x 2 + r*(x 3 + r*x 4)))
def Small (m : ℤ) (x : Num) := ∀ i, |x i| ≤ m
def constant (z : ℤ) : Num := ![z,0,0,0,0]

@[simp] theorem value_add (r : ℤ) (x y : Num) :
    value r (x+y) = value r x + value r y := by simp [value]; ring
@[simp] theorem value_sub (r : ℤ) (x y : Num) :
    value r (x-y) = value r x - value r y := by simp [value]; ring
@[simp] theorem value_neg (r : ℤ) (x : Num) : value r (-x) = -value r x := by
  simp [value]; ring
@[simp] theorem value_mul (r a : ℤ) (x : Num) : value r (a • x) = a * value r x := by
  simp [value]; ring
@[simp] theorem value_const (r a : ℤ) : value r (constant a) = a := by simp [value,constant]

theorem small_const (a : ℤ) : Small |a| (constant a) := by
  intro i; fin_cases i <;> simp [constant]

theorem Small.sub {m n : ℤ} {x y : Num} (h : Small m x) (k : Small n y) :
    Small (m+n) (x-y) := fun i => (abs_sub _ _).trans (add_le_add (h i) (k i))

theorem Small.scale {m : ℤ} {x : Num} (h : Small m x) (a : ℤ) :
    Small (|a| *m) (a • x) := by
  intro i
  rw [Pi.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

theorem Small.weaken {m n : ℤ} {x : Num} (h : Small m x) (k : m ≤ n) :
    Small n x := fun i => (h i).trans k

def top (r : ℤ) (x : Num) :=
  (((x 0 / r + x 1)/r + x 2)/r + x 3)/r + x 4

theorem pass {a b r : ℤ} (h : 0 < r) : 0 ≤ a+r*b ↔ 0 ≤ a/r+b := by
  rw [← Int.add_mul_ediv_left a b h.ne', Int.le_ediv_iff_mul_le h, zero_mul]

theorem top_correct {r : ℤ} (h : 0 < r) (x : Num) : 0 ≤ value r x ↔ 0 ≤ top r x := by
  unfold value top
  rw [pass h,← add_assoc,pass h,← add_assoc,pass h,← add_assoc,pass h]

theorem carry_bound {r m a b : ℤ} (hr : 2 ≤ r) (hm : 0 ≤ m)
    (ha : |a| ≤ 2*m) (hb : |b| ≤ m) : |a/r+b| ≤ 2*m := by
  have hp : 0 < r := by omega
  obtain ⟨h1,h2⟩ := abs_le.mp ha
  have hd : |a/r| ≤ m := by
    rw [abs_le,Int.le_ediv_iff_mul_le hp]
    refine ⟨by nlinarith,Int.le_of_lt_add_one ((Int.ediv_lt_iff_lt_mul hp).mpr ?_)⟩
    nlinarith
  exact (abs_add_le _ _).trans (by omega)

theorem radix_pos (w : ℕ) : 0 < radix w := by unfold radix; positivity

theorem modulus_eq (w : ℕ) : (2:ℤ)^w = radix w ^ 2 * adjust w := by
  unfold radix adjust
  rw [← pow_mul,← pow_add,show w/2*2+w%2=w by omega]

theorem adjust_bounds (w : ℕ) : 1 ≤ adjust w ∧ adjust w ≤ 2 := by
  unfold adjust
  rcases Nat.mod_two_eq_zero_or_one w with h|h <;> simp [h]

def parts (w : ℕ) (a b c : ℤ) : Num :=
  ![a % radix w, a / radix w, adjust w*(b % radix w),
    adjust w*(b / radix w), adjust w^2*c]

theorem parts_value (w : ℕ) (a b c : ℤ) :
    value (radix w) (parts w a b c) = a + 2^w*(b + 2^w*c) := by
  simp [value,parts,modulus_eq]
  have ha := Int.emod_add_mul_ediv a (radix w)
  have hb := Int.emod_add_mul_ediv b (radix w)
  linear_combination ha + (radix w ^ 2 * adjust w) * hb

theorem parts_size {a b c : ℤ} (ha : 0 ≤ a ∧ a < 2^w) (hb : 0 ≤ b ∧ b < 2^w)
    (hc : 0 ≤ c ∧ c ≤ 1) : Small (4*radix w) (parts w a b c) := by
  have h := radix_pos w
  obtain ⟨he,he'⟩ := adjust_bounds w
  have coeff (x : ℤ) (hx : 0 ≤ x ∧ x < 2^w) :
      |x % radix w| ≤ radix w ∧ |x / radix w| ≤ 2*radix w := by
    rw [modulus_eq] at hx
    rw [abs_of_nonneg (Int.emod_nonneg _ h.ne'),abs_of_nonneg (Int.ediv_nonneg hx.1 h.le)]
    exact ⟨(Int.emod_lt_of_pos _ h).le,le_of_lt ((Int.ediv_lt_iff_lt_mul h).mpr
      (hx.2.trans_le (by nlinarith [sq_nonneg (radix w)])))⟩
  obtain ⟨ha1,ha2⟩ := coeff a ha
  obtain ⟨hb1,hb2⟩ := coeff b hb
  intro i
  fin_cases i <;> simp [parts,abs_mul,abs_of_nonneg (by omega : 0 ≤ adjust w),
    abs_of_nonneg hc.1] <;> nlinarith [sq_nonneg (adjust w)]

end NormANN.Wide
