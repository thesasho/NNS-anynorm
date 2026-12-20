import NormANN.Source.Proof.Compose
import NormANN.Source.Proof.BuildMachine
import NormANN.StandardWidth

namespace NormANN.Source
noncomputable section

/-- One answer function for each fixed random image, valid after arbitrary
    replacement of scratch and stack between the two invocations. -/
theorem machines (s : Shape) (hw : s.Room)
    (pb : buildProgram.code.size ≤ s.w) (pq : queryProgram.code.size ≤ s.w)
    (N : John s.d) (a : Tuple s.d → ℤ) (ha : Accurate N (oracleBits s.d s.k) a)
    (P : Fin s.n → Tuple s.d) (hp : s.Legal P) :
    s.Implements buildProgram queryProgram (oracleBits s.d s.k) s.budget N a P :=
  compose hw pb pq ha (fun {_} => build_machine hw ha hp) (fun {_ _} => query_machine hw ha hp)


/-- An explicit witness statement. The program-size bounds and the widths
    of all reachable frames are independent of the input parameters. -/
theorem uniform (s : Shape) (ε : ℝ) (he : 0 < ε) (he' : ε < 1) (hk : s.k = ⌈2/ε⌉₊)
    (hw : 2^55 * s.bits ≤ s.w) :
    let b := oracleBits s.d s.k
    1 ≤ b ∧ b ≤ 2^55 * Nat.clog 2 (2*s.d*s.k) ∧ s.Bounds s.budget ε (2^55) ∧
    ∀ (N : John s.d) (a : Tuple s.d → ℤ), Accurate N b a →
    ∀ P : Fin s.n → Tuple s.d, s.Legal P →
      s.Implements buildProgram queryProgram b s.budget N a P := by
  have bound : 65536 ≤ s.w := (by decide : 65536 ≤ 2^55).trans
    ((Nat.le_mul_of_pos_right _ s.bit_pos).trans hw)
  exact ⟨s.precision.1,s.precision.2.trans (Nat.mul_le_mul_right _ (by decide)),
    s.bounds he he' hk le_rfl,machines s (s.sufficient le_rfl hw)
      (Build.small.1.trans bound) (Query.small.1.trans bound)⟩

theorem verified : Target :=
  ⟨buildProgram,queryProgram,oracleBits,Shape.budget,2^55,by decide,uniform⟩

noncomputable def standard {n d B : ℕ} (hn : 0 < n) (hd : 0 < d) (hB : 0 < B)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1) : Shape :=
  Shape.standardFor buildProgram queryProgram hn hd hB he he'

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
  Shape.standard_width_for buildProgram queryProgram machines hn hd hB he he'

end
end NormANN.Source
