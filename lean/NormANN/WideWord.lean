import NormANN.Shift
namespace NormANN.Wide
open WordRam

abbrev Digits (w : ℕ) := Fin 5 → Word w
def encode (w : ℕ) (x : Num) : Digits w := fun i => BitVec.ofInt w (x i)

def scale (a : Word w) (x : Digits w) : Digits w := fun i => a*x i

@[simp] theorem encode_scale (w : ℕ) (a : ℤ) (x : Num) :
    scale (BitVec.ofInt w a) (encode w x) = encode w (a • x) := by
  funext i; simp [encode,scale,BitVec.ofInt_mul]

@[simp] theorem encode_sub (w : ℕ) (x y : Num) :
    encode w x - encode w y = encode w (x-y) := by
  funext i; simp [encode,sub_eq_add_neg,BitVec.ofInt_add,BitVec.ofInt_neg,BitVec.sub_eq_add_neg]

@[simp] theorem encode_add (w : ℕ) (x y : Num) :
    encode w x + encode w y = encode w (x+y) := by
  funext i; simp [encode,BitVec.ofInt_add]

@[simp] theorem encode_neg (w : ℕ) (x : Num) :
    -encode w x = encode w (-x) := by
  funext i; simp [encode,BitVec.ofInt_neg]

def signTest (width : Word w) (x : Digits w) :=
  let c := carry width
  positive width (c (c (c (c (x 0) (x 1)) (x 2)) (x 3)) (x 4))

theorem sign_correct (hw : 2 ≤ w) {x : Num} {m : ℤ} (hs : Small m x)
    (fit : 4*m < ((2^w:ℕ):ℤ)) :
    signTest (word w w) (encode w x) ↔ 0 ≤ value (radix w) x := by
  have hm := (abs_nonneg _).trans (hs 0)
  have hr : 2 ≤ radix w := by simpa using! pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) (show 1 ≤ w/2 by omega)
  have he (i : Fin 5) : (encode w x i).toInt = x i := port_value (by linarith [hs i])
  have c {z : Word w} {a : ℤ} (i : Fin 5) (h : z.toInt = a ∧ |a| ≤ 2*m) :
      (carry (word w w) z (encode w x i)).toInt = a / radix w + x i ∧
      |a / radix w + x i| ≤ 2*m := by
    rw [carry_eq hw _ _ hm fit (h.1.symm ▸ h.2) (by rw [he]; exact hs i),h.1,he]
    exact ⟨rfl,carry_bound hr hm h.2 (hs i)⟩
  have h := c 4 (c 3 (c 2 (c 1 (z := encode w x 0) (a := x 0) ⟨he 0,by linarith [hs 0]⟩)))
  unfold signTest
  dsimp only
  rw [positive_iff (by omega),h.1,top_correct (radix_pos w)]
  rfl

theorem compare (hw : 2 ≤ w) {x y : Num} {m n : ℤ} (hx : Small m x) (hy : Small n y)
    (fit : 4*(n+m) < ((2^w:ℕ):ℤ)) :
    signTest (word w w) (encode w y - encode w x) ↔ value (radix w) x ≤ value (radix w) y := by
  rw [encode_sub,sign_correct hw (hy.sub hx) fit,value_sub,sub_nonneg]

def splitWord (width a b c : Word w) : Digits w :=
  let k := halfWidth width
  let r := power width k
  let e := power width (unsignedMod width 2)
  ![unsignedMod a r, unsignedShiftRight a k, e*unsignedMod b r,
    e*unsignedShiftRight b k, e*e*c]

theorem splitWord_eq (hw : 2 ≤ w) (a b c : Word w) :
    splitWord (word w w) a b c = encode w (parts w a.toNat b.toNat c.toNat) := by
  have h : w < modulus w := Nat.lt_two_pow_self
  have hh : w/2 < w := by omega
  have hz : 2 < modulus w := by omega
  have e2 : (2:Word w).toNat = 2 := word_toNat_of_lt hz
  have he : unsignedMod (word w w) (2:Word w) = word w (w%2) := by
    unfold unsignedMod; rw [e2,word_toNat_of_lt h]
  have em (x : Word w) :
      unsignedMod x (word w (2^(w/2))) = BitVec.ofInt w (x.toNat % radix w) := by
    rw [unsignedMod,word_toNat_of_lt (Nat.pow_lt_pow_right (by decide) hh)]
    rw [word,← BitVec.ofInt_natCast]; push_cast; rfl
  have es (x : Word w) :
      unsignedShiftRight x (word w (w/2)) = BitVec.ofInt w (x.toNat / radix w) := by
    rw [unsignedShiftRight,word_toNat_of_lt (hh.trans h),Nat.shiftRight_eq_div_pow]
    rw [word,← BitVec.ofInt_natCast]; push_cast; rfl
  have ea : word w (2^(w%2)) = BitVec.ofInt w (adjust w) := by
    rw [word,← BitVec.ofInt_natCast]; push_cast; rfl
  rw [splitWord]
  simp only [half_width (by omega : 0 < w),he,power_eq (by omega : w%2 ≤ w),power_eq hh.le,
    ea,em,es]
  funext i; fin_cases i <;> simp [encode,parts,sq,BitVec.ofInt_mul]

end NormANN.Wide
