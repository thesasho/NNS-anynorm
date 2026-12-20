import NormANN.Width

namespace NormANN.Asm
open WordRam

variable {s : Shape}

set_option exponentiation.threshold 5000 in
theorem count_fits (hw : s.Room) : 4096*s.n < modulus s.w := by
  have h : 2^12*s.n ≤ s.widthBase^12*s.widthBase :=
    Nat.mul_le_mul (Nat.pow_le_pow_left s.double 12) (by have := s.base_facts.1; omega)
  rw [← pow_succ] at h
  exact (h.trans (Nat.pow_le_pow_right (by have := s.double; omega) (by decide : 12+1 ≤ 4099))).trans_lt
    (s.addresses hw)

end NormANN.Asm
