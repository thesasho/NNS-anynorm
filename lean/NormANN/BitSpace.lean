import NormANN.Finish
import NormANN.StandardWidth

namespace NormANN.Shape
open Asm

noncomputable def standard {n d B : ℕ} (hn : 0 < n) (hd : 0 < d) (hB : 0 < B)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1) : Shape :=
  standardFor buildProgram queryProgram hn hd hB he he'

/-- The uniform programs with a chosen width, including a bit bound on the
    combined memory of both phases. No upper bound on B is required. -/
theorem standard_width {n d B : ℕ} (hn : 0 < n) (hd : 0 < d) (hB : 0 < B)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    let v := standard hn hd hB he he'
    let widthConstant := 16384 + buildProgram.code.size + queryProgram.code.size
    v.w ≤ B+widthConstant*v.bits ∧
    ((v.allWords*v.w:ℕ):ℝ) ≤ (B+widthConstant:ℝ)*((n:ℝ)^(1+ε)*((2*d:ℝ)*v.k)^4096) ∧
    1 ≤ oracleBits d v.k ∧ oracleBits d v.k ≤ 992*Nat.clog 2 (2*d*v.k) ∧
    v.Bounds v.budget ε (2^55) ∧
    ∀ (N : John d) (a : Tuple d → ℤ), Accurate N (oracleBits d v.k) a →
    ∀ P : Fin n → Tuple d, v.Legal P →
      v.Implements buildProgram queryProgram (oracleBits d v.k) v.budget N a P :=
  standard_width_for buildProgram queryProgram Shape.machines hn hd hB he he'

end NormANN.Shape
