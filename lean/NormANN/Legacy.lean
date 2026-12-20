import NormANN.BuildCode

import NormANN.StandardWidth

namespace NormANN.Legacy
open WordRam Asm
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

/-- Preprocessing and lookup share only the retained prefix and the norm oracle.
    The second random memory is arbitrary, including on failing queries. -/
theorem machines (s : Shape) (hw : s.Room)
    (pb : buildProgram.code.size ≤ s.w) (pq : queryProgram.code.size ≤ s.w)
    (N : John s.d) (a : Tuple s.d → ℤ) (ha : Accurate N (oracleBits s.d s.k) a)
    (P : Fin s.n → Tuple s.d) (hp : s.Legal P) :
    s.Implements buildProgram queryProgram (oracleBits s.d s.k) s.budget N a P := by
  have valid : (s.setup a).Valid N := ⟨s.hd,s.hk1,ha⟩
  obtain ⟨hc,hl,_,hr,_,_⟩ := s.room_facts hw
  obtain ⟨sound,complete⟩ := valid.answers_ram hc hl hr P
  refine ⟨s.fits hw buildProgram queryProgram pb pq,?_⟩
  intro mem data
  refine ⟨(s.setup a).answer hc hl P,?_,fun ρ q _ => sound ρ q,fun q _ => complete q⟩
  intro ρ
  obtain ⟨idx,run,kept,hi⟩ := build_machine hw ha hp data ρ
  refine ⟨idx,run,kept,?_⟩
  intro q box out moved loaded ρ'
  have hidx := hi.frame (out := Codec.raw out) (fun i hi =>
    moved (word s.w i) ((Nat.mod_le i _).trans_lt hi))
  have depth := ((s.setup a).build_size P (s.image a hw ρ)).2.1
  exact query_machine hw ha hp _ hidx depth box loaded ρ'

/-- Two fixed word-RAM programs meet the public near-neighbor specification. -/
theorem verified : Target := by
  let C := 2^55 + buildProgram.code.size + queryProgram.code.size
  have hc : 2^55 ≤ C := by unfold C; omega
  refine ⟨buildProgram,queryProgram,oracleBits,Shape.budget,C,by omega,?_⟩
  intro s ε he he' hk hw
  have hsize := (Nat.le_mul_of_pos_right C s.bit_pos).trans hw
  have pb : buildProgram.code.size ≤ s.w := by unfold C at hsize; omega
  have pq : queryProgram.code.size ≤ s.w := by unfold C at hsize; omega
  exact ⟨s.precision.1,s.precision.2.trans
    (Nat.mul_le_mul_right _ ((by decide : 992 ≤ 2^55).trans hc)),
    s.bounds he he' hk hc,machines s (s.sufficient hc hw) pb pq⟩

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

private def expected (p : NormANN.Program) (n : Nat) : Bool :=
  p.code.size == n && p.code[n-1]? == some .halt && !isPort p (n-1)

#guard expected buildProgram 7441672
#guard expected queryProgram 4913880

end
end NormANN.Legacy
