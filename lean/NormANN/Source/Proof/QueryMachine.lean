import NormANN.Source.Proof.QueryEntry

namespace NormANN.Source
open WordRam RamLang RamLang.Compiler Port

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {s : Shape} {a : Tuple s.d → ℤ} {N : John s.d} {P : Fin s.n → Tuple s.d}
    {q : Tuple s.d}

theorem query_machine (hw : s.Room) (ha : Accurate N (oracleBits s.d s.k) a) (hp : s.Legal P)
    {mem : DataMemory s.w} (idx : (s.setup a).Index s.n)
    (hi : Asm.Indexed (Codec.raw mem) (s.setup a) (s.room_facts hw).1 P idx)
    (ht : ∀ i, (idx i).depth ≤ height s.n) (hq : InBox (2*s.B) q) (hx : containsPoint mem s.keep q)
    (ρ : RandomMemory s.w) :
    ∃ out, Runs queryProgram a ρ (oracleBits s.d s.k) s.keep s.budget.query (s.start s.keep mem) out ∧
      out.regs 0 = Query.answer s.w ((s.setup a).query P q idx) := by
  let post : Post s.d s.w := fun flow _ xs =>
    flow = .returned (Query.answer s.w ((s.setup a).query P q idx)) ∧
    Safe (Adapter.env s false queryStack hw a ρ (oracleBits s.d s.k)) s.keep s.budget.query xs
  have main := Adapter.machine (post := post) (build := false) (space := queryStack)
    (peak := 234) (work := Query.entryWork s) Query.library.toLibrary hw a ρ
    (oracleBits s.d s.k) mem (Query.fits hw) Query.entry Query.regular rfl
    (by decide) (by decide) (Query.query_time s)
  have ok : ∀ f t xs, post f t xs → (∃ v, f = .returned v) ∧
      Safe (Adapter.env s false queryStack hw a ρ (oracleBits s.d s.k)) s.keep s.budget.query xs :=
    fun _ _ _ h => ⟨⟨_,h.1⟩,h.2⟩
  suffices ∃ t out xs, Runs queryProgram a ρ (oracleBits s.d s.k) s.keep s.budget.query
      (s.start s.keep mem) t ∧ post (.returned (t.regs 0)) out xs ∧
      ApplicationMemory (Adapter.stack s false queryStack) out t.mem by
    obtain ⟨t,_,_,run,⟨ret,_⟩,_⟩ := this
    exact ⟨t,run,Flow.returned.inj ret⟩
  refine main ?_ ok
  intro m h preserve
  have live (i : Nat) (lt : i < s.keep+4*s.d) := preserve (word s.w i) ((Nat.mod_le _ _).trans_lt lt)
  have placed := hi.frame (out := Codec.raw m) (fun i lo => live i (by change i < s.keep at lo; omega))
  have loaded : containsPoint m s.keep q := fun i j => (live _ (by omega)).trans (hx i j)
  obtain ⟨_,_,xs,i,j,ev,safe,time,peak,_⟩ := Query.entry_run (free := 234)
    hw ha hp ρ h placed ht hq loaded le_rfl
  exact Contract.ofEval ev ⟨rfl,safe⟩ time peak

end NormANN.Source
