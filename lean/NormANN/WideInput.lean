import NormANN.WideWord
namespace NormANN.Wide
open WordRam

def input (width : Word w) (a : Fin 4 → Word w) : Digits w :=
  let x := splitWord width (a 1) (a 2) (a 3)
  if (a 0).toNat = 0 then x else -x

def unpackDigits (a : Fin 4 → Word w) : Num :=
  let x := parts w (a 1).toNat (a 2).toNat (a 3).toNat
  if (a 0).toNat = 0 then x else -x

theorem input_eq (hw : 2 ≤ w) (a : Fin 4 → Word w) :
    input (word w w) a = encode w (unpackDigits a) := by
  simp only [input,unpackDigits,splitWord_eq hw]
  split <;> simp

theorem unpackDigits_value (a : Fin 4 → Word w) :
    value (radix w) (unpackDigits a) = unpack a := by
  simp only [unpackDigits,unpack]
  split <;> simp [parts_value]

theorem input_correct (hw : 2 ≤ w) {z : ℤ} (hz : |z| ≤ (2:ℤ)^(2*w)) :
    let a := encoded w z
    let x := unpackDigits a
    input (word w w) a = encode w x ∧ value (radix w) x = z ∧ Small (4*radix w) x := by
  refine ⟨input_eq hw _,(unpackDigits_value _).trans (unpack_correct (by omega) hz),?_⟩
  have ht : z.natAbs ≤ (2:ℕ)^(2*w) := by
    have he : (z.natAbs:ℤ) ≤ (2:ℤ)^(2*w) := by simpa using! hz
    exact_mod_cast he
  have hc : (encoded w z 3).toNat ≤ 1 := by
    change (z.natAbs / 2^(w*2)) % 2^w ≤ 1
    apply (Nat.mod_le _ _).trans
    rw [mul_comm w 2]
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have : 0 < 2^(2*w) := by positivity
    omega
  have dig (i : Fin 4) : 0 ≤ ((encoded w z i).toNat:ℤ) ∧ ((encoded w z i).toNat:ℤ) < 2^w :=
    ⟨by positivity,by exact_mod_cast (encoded w z i).isLt⟩
  have he := parts_size (a := (encoded w z 1).toNat) (b := (encoded w z 2).toNat)
    (c := (encoded w z 3).toNat) (w := w) (dig 1) (dig 2) ⟨by positivity,by exact_mod_cast hc⟩
  unfold unpackDigits
  dsimp only
  split
  · exact he
  · intro i; rw [Pi.neg_apply,abs_neg]; exact he i

def scaleInput (width B : Word w) :=
  splitWord width (power width B) (if B = width then 1 else 0) 0

theorem scale_correct (hw : 2 ≤ w) (hB : B ≤ w) :
    ∃ x, scaleInput (word w w) (word w B) = encode w x ∧
      value (radix w) x = 2^B ∧ Small (4*radix w) x := by
  rw [scaleInput,power_eq hB,splitWord_eq hw]
  have ht : w < modulus w := Nat.lt_two_pow_self
  have hlt : 1 < modulus w := by omega
  by_cases h : B = w
  · subst B
    rw [ite_eq_left rfl,word_toNat,Nat.mod_self,show (1:Word w).toNat = 1 from word_toNat_of_lt hlt]
    refine ⟨_,rfl,by simp [parts_value],?_⟩
    apply parts_size <;> simp [one_lt_pow₀ (by norm_num : (1:ℤ) < 2) (by omega : w ≠ 0)]
  · have hn := (word_eq_iff_of_lt (hB.trans_lt ht) ht).not.mpr h
    have hp : (2:ℕ)^B < modulus w := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [ite_eq_right hn,word_toNat_of_lt hp]
    refine ⟨_,rfl,by simp [parts_value],?_⟩
    apply parts_size
    · exact ⟨by positivity,by exact_mod_cast hp⟩
    · simp
    · simp

end NormANN.Wide
