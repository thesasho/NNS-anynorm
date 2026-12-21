import NormANN.Wide
namespace NormANN.Wide
open WordRam

/-- Construct 2^n mod 2^w in a bounded number of operations, including n = w. -/
def power (width n : Word w) : Word w :=
  unsignedShiftRight (0-1) (width-n) + 1

theorem power_eq {n : ℕ} (h : n ≤ w) : power (word w w) (word w n) = word w (2^n) := by
  have hw : w < modulus w := Nat.lt_two_pow_self
  have eq : (0-1 : Word w) = ~~~(0:Word w) := by rw [BitVec.not_eq_neg_add]; simp
  have e : 2^(w-n)*(2:ℕ)^n = 2^w := by rw [← pow_add,Nat.sub_add_cancel h]
  have hp : 0 < (2:ℕ)^w := by positivity
  have he := Nat.mul_sub_div 0 (2^(w-n)) (2^n) (by rw [e]; exact hp)
  rw [e,Nat.zero_div] at he
  rw [power,eq,word_sub w n (h.trans_lt hw) h]
  apply BitVec.eq_of_toNat_eq
  rw [add_toNat,unsignedShiftRight_toNat,BitVec.toNat_not,
    word_toNat_of_lt (show w-n < modulus w by omega)]
  by_cases h0 : w = 0
  · subst w; simp [modulus,Nat.mod_one]
  · have hm : (1:Word w).toNat = 1 := word_toNat_of_lt (show 1 < modulus w by omega)
    simp only [Nat.zero_add] at he
    rw [hm,show (0:Word w).toNat = 0 by rfl,Nat.sub_zero,he,Nat.sub_add_cancel (by exact Nat.one_le_pow _ 2 (by decide) : 1 ≤ 2^n)]
    rfl

def halfWidth (width : Word w) : Word w := unsignedShiftRight width 1

theorem half_width (hw : 0 < w) : halfWidth (word w w) = word w (w/2) := by
  apply BitVec.eq_of_toNat_eq
  have h := Nat.lt_two_pow_self (n := w)
  rw [halfWidth,unsignedShiftRight_toNat,word_toNat_of_lt h,word_toNat_of_lt
    (show w/2 < modulus w from (Nat.div_le_self w _).trans_lt h)]
  rw [show (1:Word w).toNat = 1 from word_toNat_of_lt (show 1 < modulus w by unfold modulus; omega), pow_one]

def flip (x : Word w) : Word w := 0-x-1
def positive (width x : Word w) : Bool :=
  decide (x.toNat < (power width (width-1)).toNat)

def arshift (width x count : Word w) : Word w :=
  if positive width x then unsignedShiftRight x count
  else flip (unsignedShiftRight (flip x) count)

theorem positive_eq (hw : 0 < w) (x : Word w) :
    positive (word w w) x = true ↔ x.msb = false := by
  have h : w < modulus w := Nat.lt_two_pow_self
  have he : (2:ℕ)^(w-1) < modulus w := Nat.pow_lt_pow_right (by decide) (by omega)
  unfold positive
  rw [show (1:Word w) = word w 1 by rfl,word_sub w 1 (show (1:ℕ) < modulus w from (show 1 ≤ w from hw).trans_lt h) hw,power_eq (by omega),word_toNat_of_lt he,
    BitVec.msb_eq_decide]
  simp

theorem positive_iff (hw : 0 < w) (x : Word w) :
    positive (word w w) x ↔ 0 ≤ x.toInt := by
  rw [positive_eq hw,BitVec.toInt_eq_msb_cond]
  have := x.isLt
  cases x.msb <;> simp only [Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,true_iff,false_iff] <;> omega

theorem arshift_eq (hw : 0 < w) (x count : Word w) :
    (arshift (word w w) x count).toInt = x.toInt / (2:ℤ)^count.toNat := by
  have flip_eq (a : Word w) : flip a = ~~~a := by simp [flip,BitVec.not_eq_neg_add]
  have he : arshift (word w w) x count = x.sshiftRight count.toNat := by
    simp only [arshift,positive_eq hw]
    cases h : x.msb with
    | false => rw [ite_eq_left rfl,unsignedShiftRight_eq,BitVec.sshiftRight_eq_of_msb_false h]
    | true => rw [ite_eq_right (by decide),flip_eq,flip_eq,unsignedShiftRight_eq,
        BitVec.sshiftRight_eq_of_msb_true h]
  rw [he,BitVec.toInt_sshiftRight,Int.shiftRight_eq_div_pow]; push_cast; rfl

def carry (width x y : Word w) : Word w := arshift width x (halfWidth width) + y

theorem carry_eq (hw : 2 ≤ w) (x y : Word w) {m : ℤ} (hm : 0 ≤ m)
    (fit : 4*m < ((2^w:ℕ):ℤ)) (ha : |x.toInt| ≤ 2*m) (hb : |y.toInt| ≤ m) :
    (carry (word w w) x y).toInt = x.toInt / radix w + y.toInt := by
  have hr : 2 ≤ radix w := by simpa only [pow_one] using! pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) (by omega : 1 ≤ w/2)
  have h := carry_bound hr hm ha hb
  have he : (arshift (word w w) x (halfWidth (word w w))).toInt = x.toInt/radix w := by
    rw [arshift_eq (by omega),half_width (by omega),word_toNat_of_lt
      ((Nat.div_le_self w 2).trans_lt Nat.lt_two_pow_self)]
    rfl
  rw [carry,BitVec.toInt_add,he]
  exact (BitVec.toInt_ofInt _).symm.trans (port_value (by linarith))

end NormANN.Wide
