import NormANN.BuildCost
namespace NormANN.Asm
open WordRam Exp
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def buildBody := forestCode.seq (assign 15 (var 5))
def buildProgram := program true buildBody

variable {s : Shape} {a : Tuple s.d → ℤ} {N : John s.d} {m : Store s.w}
    {P : Fin s.n → Tuple s.d}

set_option exponentiation.threshold 5000 in
theorem count_fits (hw : s.Room) : 4096*s.n < modulus s.w := by
  have h : 2^12*s.n ≤ s.widthBase^12*s.widthBase :=
    Nat.mul_le_mul (Nat.pow_le_pow_left s.double 12) (by have := s.base_facts.1; omega)
  rw [← pow_succ] at h
  exact (h.trans (Nat.pow_le_pow_right (by have := s.double; omega) (by decide : 12+1 ≤ 4099))).trans_lt
    (s.addresses hw)

theorem build_run (hw : s.Room) (ρ : RandomMemory s.w)
    (ha : Accurate N (oracleBits s.d s.k) a) (hp : s.Legal P)
    (h : Params s true m) (hd : ∀ i, Image m (4*s.d*i.val) (P i)) :
    ∃ t, Steps (context s hw true a ρ) buildBody m t (buildTime s) ∧
      t.loc 15 = word s.w s.keep ∧
      Indexed t.data (s.setup a) (s.room_facts hw).1 P ((s.setup a).build P (s.image a hw ρ)) := by
  let c := context s hw true a ρ
  have hf : trialCap s.k < modulus s.w := by
    have hv : (word s.w (trialCap s.k)).toNat = trialCap s.k := params_read s hw 10
    rw [← hv]; exact BitVec.isLt _
  have hc : copies s.n s.k < modulus s.w := by
    have hv : (word s.w (copies s.n s.k)).toNat = copies s.n s.k := params_read s hw 9
    rw [← hv]; exact BitVec.isLt _
  have hb : Builder c m (s.setup a) N P :=
    ⟨setup_kernel true hw ρ ha hp h hd,rfl,rfl,(s.room_facts hw).2.2.2.1,count_fits hw,
      h 0 (by decide),h 10 (by decide),hf,h 8 (by decide)⟩
  have hs : Starter c m (s.setup a) N P := ⟨hb,h 1 (by decide),h 9 (by decide),h 12 (by decide)⟩
  obtain ⟨t,hr,he,hi⟩ := forest_run hs s.hn (s.room_facts hw).1 (s.room_facts hw).2.1 hc
  have hv := Run.set c t 15 (var 5) (word s.w s.keep) (by decide) he
  exact ⟨_,hr.seq hv.steps,Store.here ..,hi⟩

theorem build_machine (hw : s.Room) (ha : Accurate N (oracleBits s.d s.k) a) (hp : s.Legal P)
    {mem : DataMemory s.w} (hm : s.Loaded mem P) (ρ : RandomMemory s.w) :
    ∃ out, Runs buildProgram a ρ (oracleBits s.d s.k) 0 s.budget.build (s.start 0 mem) out ∧
      out.regs 0 = word s.w s.keep ∧
      Indexed (Codec.raw out.mem) (s.setup a) (s.room_facts hw).1 P
        ((s.setup a).build P (s.image a hw ρ)) := by
  let post := fun t : Store s.w => t.loc 15 = word s.w s.keep ∧
    Indexed t.data (s.setup a) (s.room_facts hw).1 P ((s.setup a).build P (s.image a hw ρ))
  have run := launch s hw true a ρ mem buildBody post
  have le : s.keep ≤ (context s hw true a ρ).top :=
    ((Nat.le_add_right _ (18*s.n)).trans (Nat.le_add_right _ (3*s.d))).trans (Nat.le_add_right _ s.d)
  suffices ∃ out t, Runs buildProgram a ρ (oracleBits s.d s.k) 0 s.budget.build
      (s.start 0 mem) out ∧ out.regs 0 = t.loc 15 ∧ post t ∧
      ∀ i, i < (context s hw true a ρ).top → out.mem (word s.w i) = t.data i by
    obtain ⟨out,t,h,hv,⟨he,hi⟩,hg⟩ := this
    exact ⟨_,h,hv.trans he,hi.frame (fun i hi => hg i (hi.trans_le le))⟩
  apply run
  intro c m h he
  have hd (i : Fin s.n) : Image m (4*s.d*i.val) (P i) :=
    fun j k => (he _ ((id_location i j k).trans_le (s.prefix_size.trans le))).trans (hm i j k)
  obtain ⟨t,⟨r,hr⟩,hval⟩ := build_run hw ρ ha hp h hd
  exact ⟨_,_,_,hr,build_time s,hval⟩

end NormANN.Asm
