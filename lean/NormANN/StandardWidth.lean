import NormANN.BitCost

namespace NormANN.Shape

/-- Choose a concrete width for arbitrary positive coordinate precision. -/
noncomputable def standardFor (buildProgram queryProgram : Program) {n d B : ℕ} (hn : 0 < n) (hd : 0 < d) (hB : 0 < B)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1) : Shape where
  n := n
  d := d
  k := ⌈2/ε⌉₊
  B := B
  w := max B (max buildProgram.code.size (max queryProgram.code.size
    (16384*Nat.clog 2 (2*n*d*⌈2/ε⌉₊))))
  hn := hn
  hd := hd
  hk := by
    have h : (1:ℝ) < 2/ε := (lt_div_iff₀ he).mpr (by linarith)
    have h' : (1:ℕ) < ⌈2/ε⌉₊ := Nat.lt_ceil.mpr (by simpa using! h)
    omega
  hB := hB
  bw := le_max_left ..

private theorem sizing (B x y z w : ℕ) (hz : 0 < z)
    (h : w = max B (max x (max y (16384*z)))) :
    w ≤ B+(16384+x+y)*z ∧ 16384*z ≤ w ∧ x ≤ w ∧ y ≤ w := by
  have h1 := Nat.le_mul_of_pos_right (16384+x+y) hz
  have h2 := Nat.mul_le_mul_right z (show 16384 ≤ 16384+x+y by omega)
  omega

/-- The uniform programs with a chosen width, including a bit bound on the
    combined memory of both phases. No upper bound on B is required. -/
theorem standard_width_for (buildProgram queryProgram : Program)
    (machines : ∀ (v : Shape), v.Room → buildProgram.code.size ≤ v.w → queryProgram.code.size ≤ v.w →
      ∀ (N : John v.d) (a : Tuple v.d → ℤ), Accurate N (oracleBits v.d v.k) a →
      ∀ P : Fin v.n → Tuple v.d, v.Legal P →
        v.Implements buildProgram queryProgram (oracleBits v.d v.k) v.budget N a P)
    {n d B : ℕ} (hn : 0 < n) (hd : 0 < d) (hB : 0 < B)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    let v := standardFor buildProgram queryProgram hn hd hB he he'
    let widthConstant := 16384 + buildProgram.code.size + queryProgram.code.size
    v.w ≤ B+widthConstant*v.bits ∧
    ((v.allWords*v.w:ℕ):ℝ) ≤ (B+widthConstant:ℝ)*((n:ℝ)^(1+ε)*((2*d:ℝ)*v.k)^4096) ∧
    1 ≤ oracleBits d v.k ∧ oracleBits d v.k ≤ 992*Nat.clog 2 (2*d*v.k) ∧
    v.Bounds v.budget ε (2^55) ∧
    ∀ (N : John d) (a : Tuple d → ℤ), Accurate N (oracleBits d v.k) a →
    ∀ P : Fin n → Tuple d, v.Legal P →
      v.Implements buildProgram queryProgram (oracleBits d v.k) v.budget N a P := by
  let v := standardFor buildProgram queryProgram hn hd hB he he'
  have hv : v.w = max B (max buildProgram.code.size (max queryProgram.code.size
      (16384*v.bits))) := rfl
  obtain ⟨hw,hr,pb,pq⟩ := sizing B buildProgram.code.size queryProgram.code.size v.bits v.w v.bit_pos hv
  exact ⟨hw,v.bit_space he rfl hw,v.precision.1,v.precision.2,v.bounds he he' rfl le_rfl,
    machines v hr pb pq⟩

end NormANN.Shape
