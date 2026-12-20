import NormANN.Source.Proof.BuildTime
import NormANN.CountFits

namespace NormANN.Source
open WordRam RamLang RamLang.Compiler Port
set_option maxRecDepth 26000
set_option maxHeartbeats 3500000

variable {s : Shape} {a : Tuple s.d → ℤ} {N : John s.d} {P : Fin s.n → Tuple s.d}

theorem Build.ready (hw : s.Room) (ha : Accurate N (oracleBits s.d s.k) a) (hp : s.Legal P)
    {m : DataMemory s.w} (hm : s.Loaded m P) (ρ : RandomMemory s.w)
    (h : Sizing.Ready s (Adapter.context s true) m) :
    Builder (Adapter.world buildTable true buildStack hw a ρ) (Adapter.context s true)
      (s.setup a) N P m := by
  have rand := (s.room_facts hw).2.2.2.1
  have fit : trialCap s.k < modulus s.w := by
    apply lt_of_le_of_lt _ rand
    exact (Nat.le_mul_of_pos_right _ (by omega : 0 < 1+sampleWords s.d s.k)).trans
      ((Nat.le_mul_of_pos_left _ (by unfold height; omega : 0 < height s.n)).trans
        (Nat.le_mul_of_pos_left _ s.copy_pos))
  exact ⟨Adapter.records _ true (by decide) hw ha hp ρ h hm,rfl,rfl,rand,Asm.count_fits hw,
    by simp [Adapter.context,Adapter.vectors,Asm.arena,Shape.setup,Shape.keep],
    h.n,h.derived ⟨5,by simp [Sizing.fields]⟩,fit,h.derived ⟨3,by simp [Sizing.fields]⟩,
    h.derived ⟨4,by simp [Sizing.fields]⟩,h.derived ⟨7,by simp [Sizing.fields]⟩⟩

theorem build_machine (hw : s.Room) (ha : Accurate N (oracleBits s.d s.k) a) (hp : s.Legal P)
    {mem : DataMemory s.w} (hm : s.Loaded mem P) (ρ : RandomMemory s.w) :
    ∃ out, Runs buildProgram a ρ (oracleBits s.d s.k) 0 s.budget.build (s.start 0 mem) out ∧
      out.regs 0 = word s.w s.keep ∧
      Asm.Indexed (Codec.raw out.mem) (s.setup a) (s.room_facts hw).1 P
        ((s.setup a).build P (s.image a hw ρ)) := by
  let idx := (s.setup a).build P (s.image a hw ρ)
  let e := Adapter.env s true buildStack hw a ρ (oracleBits s.d s.k)
  let post : Post s.d s.w := fun flow out xs =>
    flow = .returned (word s.w s.keep) ∧
    Asm.Indexed (Codec.raw out) (s.setup a) (s.room_facts hw).1 P idx ∧
    Safe e 0 s.budget.build xs
  have main := Adapter.machine (post := post) (build := true) (space := buildStack)
    (peak := 336) (work := Build.work s.n s.d s.k) Build.library.toLibrary hw a ρ
    (oracleBits s.d s.k) mem (Build.fits hw) Build.entry Build.regular rfl
    (by decide) (by decide) (Build.build_time s)
  have ok : ∀ f t xs, post f t xs → (∃ v, f = .returned v) ∧ Safe e 0 s.budget.build xs :=
    fun _ _ _ h => ⟨⟨_,h.1⟩,h.2.2⟩
  suffices ∃ t out xs, Runs buildProgram a ρ (oracleBits s.d s.k) 0 s.budget.build (s.start 0 mem) t ∧
      post (.returned (t.regs 0)) out xs ∧ ApplicationMemory (Adapter.stack s true buildStack) out t.mem by
    obtain ⟨t,out,_,run,⟨ret,placed,_⟩,app⟩ := this
    refine ⟨t,run,Flow.returned.inj ret,placed.frame ?_⟩
    intro i hi
    apply app
    have lo : (word s.w i).toNat < s.keep := (Nat.mod_le _ _).trans_lt hi
    simp only [Region.Contains,Adapter.stack,Adapter.context,Adapter.vectors,ite_true]
    omega
  refine main ?_ ok
  intro m h preserve
  have ready : Sizing.Ready s (Adapter.context s true) m := h
  have loaded : s.Loaded m P := by
    intro i j l
    have lim := Nat.mul_le_mul_left (4*s.d) i.isLt
    rw [Nat.mul_succ] at lim
    refine (preserve _ ((Nat.mod_le _ _).trans_lt ?_)).trans (hm i j l)
    change 4*s.d*i.val+4*j.val+l.val < 4*s.d*s.n
    omega
  obtain ⟨_,_,⟨xs,i,j,ev,safe,time,peak,_⟩,placed⟩ :=
    Build.entry_run (free := 336) Build.library (Build.ready hw ha hp loaded ρ ready) le_rfl
      s.hn (s.room_facts hw).1 (s.room_facts hw).2.1 (Adapter.copies_fit s hw) ready.kept
  exact Contract.ofEval ev ⟨rfl,placed,safe⟩ time peak

end NormANN.Source
