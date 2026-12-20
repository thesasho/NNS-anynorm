import NormANN.Source.Proof.QueryMachine

namespace NormANN.Source
open WordRam

variable {s : Shape} {a : Tuple s.d → ℤ} {N : John s.d} {P : Fin s.n → Tuple s.d}

theorem compose {b q : Program} (hw : s.Room) (pb : b.code.size ≤ s.w) (pq : q.code.size ≤ s.w)
    (ha : Accurate N (oracleBits s.d s.k) a)
    (build : ∀ {mem : DataMemory s.w}, s.Loaded mem P → ∀ ρ,
      ∃ out, Runs b a ρ (oracleBits s.d s.k) 0 s.budget.build (s.start 0 mem) out ∧
        out.regs 0 = word s.w s.keep ∧
        Asm.Indexed (Codec.raw out.mem) (s.setup a) (s.room_facts hw).1 P
          ((s.setup a).build P (s.image a hw ρ)))
    (query : ∀ {x} {mem : DataMemory s.w} (idx : (s.setup a).Index s.n),
      Asm.Indexed (Codec.raw mem) (s.setup a) (s.room_facts hw).1 P idx →
      (∀ i, (idx i).depth ≤ height s.n) → InBox (2*s.B) x → containsPoint mem s.keep x → ∀ ρ,
      ∃ out, Runs q a ρ (oracleBits s.d s.k) s.keep s.budget.query (s.start s.keep mem) out ∧
        out.regs 0 = Query.answer s.w ((s.setup a).query P x idx)) :
    s.Implements b q (oracleBits s.d s.k) s.budget N a P := by
  have valid : (s.setup a).Valid N := ⟨s.hd,s.hk1,ha⟩
  obtain ⟨hc,hl,_,hr,_,_⟩ := s.room_facts hw
  obtain ⟨sound,complete⟩ := valid.answers_ram hc hl hr P
  refine ⟨s.fits hw b q pb pq,?_⟩
  intro mem data
  refine ⟨(s.setup a).answer hc hl P,?_,fun ρ x _ => sound ρ x,fun x _ => complete x⟩
  intro ρ
  obtain ⟨idx,run,kept,hi⟩ := build data ρ
  refine ⟨idx,run,kept,?_⟩
  intro x box out moved loaded ρ'
  have hidx := hi.frame (out := Codec.raw out) (fun i hi =>
    moved (word s.w i) ((Nat.mod_le i _).trans_lt hi))
  have depth := ((s.setup a).build_size P (s.image a hw ρ)).2.1
  exact query _ hidx depth box loaded ρ'

end NormANN.Source
