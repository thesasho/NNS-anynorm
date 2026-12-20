import NormANN.Source.Correctness

namespace NormANN
open Source

/-- The public programs share only the retained prefix and the accurate oracle. -/
theorem Shape.machines (s : Shape) (hw : s.Room)
    (pb : buildProgram.code.size ≤ s.w) (pq : queryProgram.code.size ≤ s.w)
    (N : John s.d) (a : Tuple s.d → ℤ) (ha : Accurate N (oracleBits s.d s.k) a)
    (P : Fin s.n → Tuple s.d) (hp : s.Legal P) :
    s.Implements buildProgram queryProgram (oracleBits s.d s.k) s.budget N a P :=
  Source.machines s hw pb pq N a ha P hp

/-- Two fixed word-RAM programs meet the public near-neighbor specification. -/
theorem verified : Target := Source.verified

end NormANN
