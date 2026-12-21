import NormANN.WideInput
namespace NormANN.Wide
open WordRam

def bisect (width : Word w) (a den : Digits w) : ℕ → Word w → Word w → Word w
  | 0, lo, _ => lo
  | t+1, lo, step =>
    let mid := lo+step
    let ok := signTest width (a - scale mid den)
    bisect width a den t (if ok then mid else lo) (unsignedShiftRight step 1)

def quotient (width : Word w) (a den : Digits w) (b : ℕ) :=
  let z := power width (word w b)
  bisect width a den (b+2) (-z) (z+z)

theorem bisect_eq (hw : 2 ≤ w) {a den : Num} {m n : ℤ}
    (ha : Small m a) (hd : Small n den) (hp : 0 < value (radix w) den)
    (hfit : 4*(m+K*n) < ((2^w:ℕ):ℤ)) (t : ℕ) (ht : t ≤ w) (z : ℤ)
    (hlo : -K ≤ z) (hhi : z+2^t ≤ K)
    (hl : z ≤ value (radix w) a / value (radix w) den)
    (hu : value (radix w) a / value (radix w) den < z+2^t) :
    bisect (word w w) (encode w a) (encode w den) t (BitVec.ofInt w z) (word w (2^(t-1))) =
      BitVec.ofInt w (value (radix w) a / value (radix w) den) := by
  induction t generalizing z with
  | zero =>
    rw [pow_zero] at hu
    rw [bisect,show z = value (radix w) a / value (radix w) den by omega]
  | succ t ih =>
    let mid := z+(2:ℤ)^t
    rw [pow_succ] at hu hhi
    have h2 : 0 < (2:ℤ)^t := by positivity
    have hm : |mid| ≤ K := abs_le.mpr (by unfold mid; omega)
    have ht' : 2^t < modulus w := Nat.pow_lt_pow_right (by decide) ht
    have he : BitVec.ofInt w z + word w (2^t) = BitVec.ofInt w mid := by
      unfold mid; rw [BitVec.ofInt_add,word,← BitVec.ofInt_natCast]; push_cast; rfl
    have hs : signTest (word w w) (encode w a - scale (BitVec.ofInt w mid) (encode w den)) ↔
        mid ≤ value (radix w) a / value (radix w) den := by
      have h := (hd.scale mid).weaken (mul_le_mul_of_nonneg_right hm
        ((abs_nonneg _).trans (hd 0)))
      rw [encode_scale,compare hw h ha hfit,value_mul,Int.le_ediv_iff_mul_le hp]
    rw [bisect]
    rw [Nat.add_sub_cancel]
    rw [he]
    by_cases h : mid ≤ value (radix w) a / value (radix w) den
    · rw [ite_eq_left (hs.mpr h)]
      cases t with
      | zero =>
        rw [pow_zero] at hu
        unfold mid at h ⊢
        rw [pow_zero] at h ⊢
        rw [bisect,show z+1 = value (radix w) a / value (radix w) den by omega]
      | succ t =>
        have hdv : unsignedShiftRight (word w (2^(t+1))) (1:Word w) = word w (2^t) := by
          rw [unsignedShiftRight,word_toNat_of_lt ht',show (1:Word w).toNat = 1 from
            word_toNat_of_lt (by unfold modulus; have := Nat.lt_two_pow_self (n := w); omega : 1 < modulus w),
            Nat.shiftRight_eq_div_pow,pow_one,pow_succ,Nat.mul_div_cancel _ (by decide)]
        rw [hdv]
        apply ih (by omega) mid (by unfold mid; omega) (by unfold mid; omega) h
        unfold mid; omega
    · rw [ite_eq_right (mt hs.mp h)]
      cases t with
      | zero =>
        unfold mid at h; rw [pow_zero] at h
        rw [bisect,show z = value (radix w) a / value (radix w) den by omega]
      | succ t =>
        have hdv : unsignedShiftRight (word w (2^(t+1))) (1:Word w) = word w (2^t) := by
          rw [unsignedShiftRight,word_toNat_of_lt ht',show (1:Word w).toNat = 1 from
            word_toNat_of_lt (by unfold modulus; have := Nat.lt_two_pow_self (n := w); omega : 1 < modulus w),
            Nat.shiftRight_eq_div_pow,pow_one,pow_succ,Nat.mul_div_cancel _ (by decide)]
        rw [hdv]
        apply ih (by omega) z hlo (by omega) hl
        exact lt_of_not_ge h

theorem quotient_eq {a den : Num} {m n : ℤ} (hb : b+2 ≤ w)
    (ha : Small m a) (hd : Small n den) (hp : 0 < value (radix w) den)
    (hfit : 4*(m+(3*2^b)*n) < ((2^w:ℕ):ℤ))
    (hq : |value (radix w) a / value (radix w) den| ≤ 2^b) :
    quotient (word w w) (encode w a) (encode w den) b =
      BitVec.ofInt w (value (radix w) a / value (radix w) den) := by
  rw [quotient,power_eq (by omega : b ≤ w)]
  rw [word_add,← mul_two,← pow_succ]
  have he : -word w (2^b) = BitVec.ofInt w (-(2:ℤ)^b) := by
    rw [BitVec.ofInt_neg,word,← BitVec.ofInt_natCast]; push_cast; rfl
  rw [he]
  obtain ⟨hl,hu⟩ := abs_le.mp hq
  have hx : 0 < (2:ℤ)^b := by positivity
  exact bisect_eq (by omega) ha hd hp hfit (b+2) hb _ (by omega)
    (by rw [pow_succ,pow_succ]; omega) hl (by rw [pow_succ,pow_succ]; omega)

end NormANN.Wide
