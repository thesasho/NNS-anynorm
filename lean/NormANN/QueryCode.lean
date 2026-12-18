import NormANN.QForest
namespace NormANN.Asm
open WordRam Exp
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

def queryInit := (assign 15 0).seq ((assign 16 (var 9)).seq (assign 17 (4*var 1*var 0)))
def queryBody := queryInit.seq lookupLoop
def queryProgram := program false queryBody
def queryTime (s : Shape) := 3+(copies s.n s.k*(1+seekTime s.n s.d s.k)+1)

theorem query_time (s : Shape) : bootTime s+queryTime s*tickCost+3 ≤ s.work := by
  have hw := s.scale.big
  have hp : 0 < s.W := by omega
  have h := (numerical_time s.hd s.hk1).2.2
  have hx : hopTime s.d s.k ≤ 2*s.W^20 := by
    have := Nat.le_pow (a := s.W) (b := 20) (by decide)
    unfold hopTime
    change paintTime s.d (digits s.d s.k) ≤ s.W^20 at h
    omega
  have hh : 1 ≤ height s.n := by unfold height; omega
  have he : 1+seekTime s.n s.d s.k ≤ height s.n*s.W^21 := by
    have h1 := Nat.mul_le_mul (by omega : height s.n+1 ≤ 2*height s.n) (Nat.add_le_add_left hx 1)
    have h2 := Nat.mul_le_mul_left (height s.n) (s.scale.absorb (i := 20))
    have h3 := Nat.le_mul_of_pos_right (height s.n) (pow_pos hp 20)
    rw [show 2*height s.n*(1+2*s.W^20) = 2*height s.n + 4*(height s.n*s.W^20) by ring] at h1
    rw [show height s.n*(16*s.W^20) = 16*(height s.n*s.W^20) by ring,
      show 20+1=21 by decide] at h2
    unfold seekTime pathTime
    omega
  have hr := Nat.mul_le_mul_left (copies s.n s.k) he
  rw [← mul_assoc] at hr
  have hx' := Nat.mul_le_mul_left s.rounds (s.scale.absorb (i := 21))
  rw [show s.rounds*(16*s.W^21)=16*(s.rounds*s.W^21) by ring,show 21+1=22 by decide] at hx'
  have h3 := Nat.le_mul_of_pos_left (s.W^21) s.round_pos
  have h4 := Nat.le_pow (a := s.W) (b := 21) (by decide)
  have h5 : queryTime s ≤ s.rounds*s.W^22 := by
    change _ ≤ s.rounds*s.W^21 at hr
    unfold queryTime; omega
  have hh' := launch_cost s 1 le_rfl (n := queryTime s) (by
    rw [one_mul]; exact h5.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by decide))))
  simpa only [one_mul] using hh'

variable {s : Shape} {hw : s.Room} {a : Tuple s.d → ℤ} {N : John s.d} {m : Store s.w}
    {P : Fin s.n → Tuple s.d} {q : Tuple s.d} {ρ : RandomMemory s.w}

theorem setup_kernel (build : Bool) (hw : s.Room) (ρ : RandomMemory s.w)
    (ha : Accurate N (oracleBits s.d s.k) a) (hp : s.Legal P)
    (h : Params s build m) (hd : ∀ i, Image m (4*s.d*i.val) (P i)) :
    Kernel (context s hw build a ρ) m (s.setup a) N P (bufferBase s build) := by
  refine ⟨h.ready,⟨s.hd,s.hk1,ha⟩,Wide.cap_shape s hw,rfl,h 3 (by decide),h 13 (by decide),
    s.bw,hp,hd,?_,h 5 (by decide),Nat.le_add_right ..,h 6 (by decide),h 11 (by decide),?_⟩
  · change prior s build ≤ bufferBase s build
    unfold prior bufferBase; split <;> omega
  · exact (show levels s.d < modulus s.w from by
      have hv : (word s.w (levels s.d)).toNat = levels s.d := params_read s hw 6
      rw [← hv]; exact BitVec.isLt _)

theorem query_run (hw : s.Room) (ρ : RandomMemory s.w)
    (ha : Accurate N (oracleBits s.d s.k) a) (hp : s.Legal P)
    (h : Params s false m) (idx : (s.setup a).Index s.n)
    (hi : Indexed m.data (s.setup a) (s.room_facts hw).1 P idx)
    (ht : ∀ i, (idx i).depth ≤ height s.n) (hq : InBox (2*s.B) q) (hx : Image m s.keep q) :
    ∃ t, Steps (context s hw false a ρ) queryBody m t (queryTime s) ∧
      t.loc 15 = resultId s.w ((s.setup a).query P q idx) := by
  let c := context s hw false a ρ
  let x := m.set 15 0
  let y := x.set 16 (word s.w (copies s.n s.k))
  let z := y.set 17 (word s.w s.inputWords)
  have hx' : Keep m x 15 := Keep.set m 15 _ (by decide)
  have hy : Keep m y 15 := hx'.save 16 _ (by decide)
  have hz : Front m z 15 (bufferBase s false) := (hy.save 17 _ (by decide)).front _
  have h1 := Run.set c m 15 0 0 (by decide) rfl
  have h2 := Run.set c x 16 (var 9) (word s.w (copies s.n s.k)) (by decide)
    ((hx'.loc _ (by decide)).trans (h 9 (by decide)))
  have h3 := Run.set c y 17 (4*var 1*var 0) (word s.w s.inputWords) (by decide) (by
    have h0 : m.loc 0 = word s.w s.n := h 0 (by decide)
    have hd : m.loc 1 = word s.w s.d := h 1 (by decide)
    rw [mul_eval,mul_eval,nat_eval,var_eval,var_eval,hy.loc _ (by decide),hd,hy.loc _ (by decide),h0,
      word_mul,word_mul]; rfl)
  have hg : Query c z (s.setup a) N P q :=
    ⟨setup_kernel false hw ρ ha hp (h.frame hz le_rfl) (fun i => hi.1 i),hq,hx⟩
  have hn : s.n < modulus s.w := by
    have hv : (word s.w s.n).toNat = s.n := params_read s hw 0
    rw [← hv]; exact BitVec.isLt _
  have hj : copies s.n s.k < modulus s.w := by
    have hv : (word s.w (copies s.n s.k)).toNat = copies s.n s.k := params_read s hw 9
    rw [← hv]; exact BitVec.isLt _
  obtain ⟨t,hr,hv⟩ := lookup_run hg idx (a := s.inputWords) (hw := (s.room_facts hw).1)
    (fun i => hi.2 i) ht hn hj (Store.here ..)
    ((hz.loc _ (by decide)).trans (h 12 (by decide)))
    ((Store.other y 17 16 _ (by decide)).trans (Store.here ..))
    (by unfold z y x; rw [Store.other _ 17 15 _ (by decide),Store.other _ 16 15 _ (by decide),Store.here])
  exact ⟨_,(h1.seq (h2.seq h3)).steps.seq hr,hv⟩

theorem query_machine (hw : s.Room) (ha : Accurate N (oracleBits s.d s.k) a) (hp : s.Legal P)
    {mem : DataMemory s.w} (idx : (s.setup a).Index s.n)
    (hi : Indexed (Codec.raw mem) (s.setup a) (s.room_facts hw).1 P idx)
    (ht : ∀ i, (idx i).depth ≤ height s.n) (hq : InBox (2*s.B) q) (hx : containsPoint mem s.keep q)
    (ρ : RandomMemory s.w) :
    ∃ out, Runs queryProgram a ρ (oracleBits s.d s.k) s.keep s.budget.query (s.start s.keep mem) out ∧
      out.regs 0 = resultId s.w ((s.setup a).query P q idx) := by
  let post := fun t : Store s.w => t.loc 15 = resultId s.w ((s.setup a).query P q idx)
  have run := launch s hw false a ρ mem queryBody post
  suffices ∃ out t, Runs queryProgram a ρ (oracleBits s.d s.k) s.keep s.budget.query
      (s.start s.keep mem) out ∧ out.regs 0 = t.loc 15 ∧ post t ∧
      ∀ i, i < (context s hw false a ρ).top → out.mem (word s.w i) = t.data i by
    obtain ⟨out,t,h,hv,hp',_⟩ := this
    exact ⟨out,h,hv.trans hp'⟩
  apply run
  intro c m h he
  have le : s.keep+4*s.d ≤ c.top :=
    (Nat.le_add_right _ (3*s.d)).trans (Nat.le_add_right _ s.d)
  have hv := hi.frame (out := m.data) (fun i hi => he i (by change i < s.keep at hi; omega))
  have hg : Image m s.keep q := by
    intro i j; rw [he _ (by omega)]; exact hx i j
  obtain ⟨t,⟨r,hr⟩,hval⟩ := query_run hw ρ ha hp h idx hv ht hq hg
  exact ⟨_,_,_,hr,query_time s,hval⟩

end NormANN.Asm
