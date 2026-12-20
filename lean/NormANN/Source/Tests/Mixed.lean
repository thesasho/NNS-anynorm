import NormANN.Source.Proof.Compose
import NormANN.BuildCode

namespace NormANN.Source.Tests

theorem old_build_new_query (s : Shape) (hw : s.Room)
    (pb : Asm.buildProgram.code.size ≤ s.w) (pq : queryProgram.code.size ≤ s.w)
    (N : John s.d) (a : Tuple s.d → ℤ) (ha : Accurate N (oracleBits s.d s.k) a)
    (P : Fin s.n → Tuple s.d) (hp : s.Legal P) :
    s.Implements Asm.buildProgram queryProgram (oracleBits s.d s.k) s.budget N a P :=
  compose hw pb pq ha (fun {_} => Asm.build_machine hw ha hp) (fun {_ _} => query_machine hw ha hp)

end NormANN.Source.Tests
