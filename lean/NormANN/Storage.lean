import NormANN.Random
namespace NormANN
open WordRam
noncomputable section

def unpack (a : Fin 4 → Word w) : ℤ :=
  let m : ℕ := (a 1).toNat + 2^w*((a 2).toNat + 2^w*(a 3).toNat)
  if (a 0).toNat = 0 then (m:ℤ) else -(m:ℤ)

theorem unpack_correct (hw : 0 < w) (hz : |z| ≤ (2:ℤ)^(2*w)) : unpack (encoded w z) = z := by
  have ha : z.natAbs ≤ (2:ℕ)^(2*w) := by
    have he : (z.natAbs:ℤ) ≤ (2:ℤ)^(2*w) := by simpa using! hz
    exact_mod_cast he
  have hm : 1 < (2:ℕ)^w := one_lt_pow₀ (by decide) hw.ne'
  have hq : z.natAbs / 2^(w*2) < 2^w := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    rw [Nat.mul_comm w 2]
    exact ha.trans_lt (lt_mul_of_one_lt_left (by positivity) hm)
  have h1 := Nat.mod_add_div z.natAbs (2^w)
  have h2 := Nat.mod_add_div (z.natAbs / 2^w) (2^w)
  rw [Nat.div_div_eq_div_mul,← pow_two,← pow_mul] at h2
  simp only [unpack,encoded,show (0 : Fin 4).val = 0 from rfl,show (1 : Fin 4).val = 1 from rfl,
    show (2 : Fin 4).val = 2 from rfl,show (3 : Fin 4).val = 3 from rfl]
  norm_num only [Nat.mul_zero,Nat.mul_one,pow_zero,Nat.div_one]
  simp only [↓reduceIte,word_toNat,modulus]
  rw [Nat.mod_eq_of_lt hq,h2,h1]
  by_cases h : z < 0
  · simp [h,Nat.mod_eq_of_lt hm,abs_of_neg h]
  · simp [h,not_lt.mp h]

end

end NormANN
