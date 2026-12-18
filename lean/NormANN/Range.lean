import NormANN.Quotient
namespace NormANN.Wide
open WordRam IntMap

structure Cap (w u : ℕ) : Prop where
  base : 16 ≤ W u
  bits : 256*u+4 ≤ w/2

theorem cap_shape (s : Shape) (h : s.Room) : Cap s.w (digits s.d s.k) := by
  have he := (digits_le s.hd s.hk1).trans
    (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 s.base_facts.2.1))
  have hb := s.bit_pos
  have hl : (65536:ℤ) ≤ W (digits s.d s.k) := by
    unfold W; exact_mod_cast s.scale.big
  unfold Shape.Room Shape.bits at *
  exact ⟨by omega,by omega⟩

theorem inc (u : ℕ) : 1 ≤ W u := one_le_pow₀ (by norm_num)
theorem Wpos (u : ℕ) : 0 < W u := inc u

theorem powW (u p : ℕ) : W u ^ p = 2^(p*u) := by unfold W; rw [← pow_mul,mul_comm]

theorem Cap.width (h : Cap w u) : 2 ≤ w := by have := h.bits; omega

theorem Cap.fit (h : Cap w u) (hp : p ≤ 256) :
    8*(W u^p * radix w) < ((2^w:ℕ):ℤ) := by
  rw [powW,radix,← pow_add,show (8:ℤ)=2^3 by norm_num,← pow_add]
  push_cast
  apply pow_lt_pow_right₀ (by norm_num)
  have := Nat.mul_le_mul_right u hp
  have := h.bits; omega

theorem Cap.signed (h : Cap w u) {z : ℤ} (hp : p ≤ 256) (hz : |z| ≤ W u^p) :
    (BitVec.ofInt w z).toInt = z := by
  apply port_value
  have h1 : 1 ≤ radix w := radix_pos _
  have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (Wpos u).le p)
  linarith [h.fit hp,abs_nonneg z]

def Rep (u p : ℕ) (a : Digits w) (z : ℤ) :=
  ∃ x : Num, a = encode w x ∧ value (radix w) x = z ∧ Small (W u^p * radix w) x

def maxWord (width : Word w) (a b : Digits w) : Digits w :=
  if signTest width (a-b) then a else b

def absWord (width : Word w) (a : Digits w) : Digits w :=
  if signTest width a then a else -a

namespace Rep
variable {a b : Digits w} {z y : ℤ}

theorem grow (ha : Rep u p a z) (hp : p ≤ r) : Rep u r a z := by
  obtain ⟨x,e,v,s⟩ := ha
  exact ⟨x,e,v,s.weaken (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (inc u) hp)
    (radix_pos w).le)⟩

theorem times (ha : Rep u p a z) (hy : |y| ≤ W u^r) :
    Rep u (r+p) (scale (BitVec.ofInt w y) a) (y*z) := by
  obtain ⟨x,rfl,rfl,s⟩ := ha
  refine ⟨y • x,encode_scale _ _ _,value_mul _ _ _,(s.scale y).weaken ?_⟩
  rw [pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_right hy (mul_nonneg (pow_nonneg (Wpos _).le _) (radix_pos _).le)

theorem sub (ha : Rep u p a z) (hb : Rep u p b y) (h : Cap w u) :
    Rep u (p+1) (a-b) (z-y) := by
  obtain ⟨x,rfl,rfl,s⟩ := ha
  obtain ⟨v,rfl,rfl,t⟩ := hb
  refine ⟨x-v,encode_sub _ _ _,value_sub _ _ _,(s.sub t).weaken ?_⟩
  rw [← two_mul,pow_succ',mul_assoc]
  exact mul_le_mul_of_nonneg_right (by have := h.base; omega)
    (mul_nonneg (pow_nonneg (Wpos _).le _) (radix_pos _).le)

theorem abs (ha : Rep u p a z) (h : Cap w u) (hp : p ≤ 256) :
    Rep u p (absWord (word w w) a) |z| := by
  obtain ⟨x,rfl,rfl,s⟩ := ha
  have fit := h.fit hp
  have h0 := (abs_nonneg _).trans (s 0)
  have he := sign_correct h.width s (by linarith)
  unfold absWord
  split
  · rename_i hh
    exact ⟨x,rfl,(abs_of_nonneg (he.mp hh)).symm,s⟩
  · rename_i hh
    rw [abs_of_neg (not_le.mp (mt he.mpr hh))]
    exact ⟨-x,encode_neg _ _,value_neg _ _,fun i => by simp [s i]⟩

theorem max (ha : Rep u p a z) (hb : Rep u p b y) (h : Cap w u) (hp : p ≤ 256) :
    Rep u p (maxWord (word w w) a b) (max z y) := by
  obtain ⟨x,rfl,rfl,s⟩ := ha
  obtain ⟨v,rfl,rfl,t⟩ := hb
  have he := compare h.width t s (by linarith [h.fit hp])
  unfold maxWord
  split
  · rename_i hh; rw [max_eq_left (he.mp hh)]; exact ⟨x,rfl,rfl,s⟩
  · rename_i hh; rw [max_eq_right (not_le.mp (mt he.mpr hh)).le]; exact ⟨v,rfl,rfl,t⟩

theorem le_iff (ha : Rep u p a z) (hb : Rep u p b y) (h : Cap w u) (hp : p ≤ 256) :
    signTest (word w w) (b-a) ↔ z ≤ y := by
  obtain ⟨x,rfl,rfl,s⟩ := ha
  obtain ⟨v,rfl,rfl,t⟩ := hb
  exact compare h.width s t (by linarith [h.fit hp])

theorem div (ha : Rep u p a z) (hb : Rep u r b y) (h : Cap w u)
    (hp : p ≤ 200) (hr : r ≤ 200) (hy : 0 < y) (hz : |z/y| ≤ 2^(32*u)) :
    quotient (word w w) a b (32*u) = BitVec.ofInt w (z/y) := by
  obtain ⟨x,rfl,rfl,s⟩ := ha.grow hp
  obtain ⟨v,rfl,rfl,t⟩ := hb.grow hr
  apply quotient_eq (by have := h.bits; omega) s t hy _ hz
  let m := W u^200*radix w
  have hm : 0 ≤ m := mul_nonneg (pow_nonneg (Wpos _).le _) (radix_pos _).le
  have h1 := mul_le_mul_of_nonneg_right (one_le_pow₀ (inc u) (n := 32)) hm
  have h3 := mul_le_mul_of_nonneg_right h.base
    (mul_nonneg (pow_nonneg (Wpos u).le 32) hm)
  have fit := h.fit (by decide : 233 ≤ 256)
  rw [show (233:ℕ) = 1+(32+200) by decide,pow_add,pow_one,pow_add,mul_assoc,
    mul_assoc] at fit
  rw [← powW u 32]
  change 4*(m+3*W u^32*m) < _
  change 8*(W u*(W u^32*m)) < _ at fit
  linarith only [fit,h1,h3,hm]

theorem coord (h : Cap w u) (hz : |z| ≤ (2:ℤ)^(2*w)) :
    Rep u 1 (input (word w w) (encoded w z)) z := by
  obtain ⟨he,hv,hs⟩ := input_correct h.width hz
  exact ⟨_,he,hv,hs.weaken (mul_le_mul_of_nonneg_right (by rw [pow_one]; have := h.base; omega)
    (radix_pos w).le)⟩

theorem powB (h : Cap w u) (hB : B ≤ w) :
    Rep u 1 (scaleInput (word w w) (word w B)) (2^B) := by
  obtain ⟨x,he,hv,hs⟩ := scale_correct h.width hB
  exact ⟨x,he,hv,hs.weaken (mul_le_mul_of_nonneg_right (by rw [pow_one]; have := h.base; omega)
    (radix_pos w).le)⟩

end Rep
end NormANN.Wide
