import NormANN.QueryEnv
namespace NormANN.Asm
open WordRam Exp
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

def pickId := mux .eq (var 64) 0 0 (refId+1)
def resume := mux .eq (var 64) 0 (mux .eq tag 1 0 leftChild) 0
def descend := mux .eq (var 64) 0 leftChild (get (var 21 + 2))
def nearStep := check.seq ((assign 20 pickId).seq (assign 21 resume))
def cutStep := paint.seq (assign 21 descend)
def isCut := mux .eq tag 3 1 0
def hop := branch tag (prepNode.seq (branch isCut cutStep nearStep)) (assign 21 0)
def path := repeatWhile (var 21) hop
def hopTime (d k : ℕ) := 10+paintTime d (digits d k)

variable {m t : Store w} {c : Context d w} {S : Setup d} {N : John d}
  {P : Fin n → Tuple d} {q : Tuple d} {a : ℕ}

theorem Exp.mux_eq (m : Store w) (x y z v : Exp) :
    (mux .eq x y z v).eval m = if x.eval m = y.eval m then z.eval m else v.eval m := by
  simp only [eval,Comparison.test,beq_iff_eq]

theorem Exp.zero_eq (m : Store w) : (0 : Exp).eval m = 0 := rfl

theorem Query.small (h : Query c m S N P q) : 3 < modulus w := by
  have := h.cap.bits
  have hw : 3 < w := by omega
  exact hw.trans Nat.lt_two_pow_self

theorem word_eq_iff {i j : ℕ} (hi : i < modulus w) (hj : j < modulus w) :
    word w i = word w j ↔ i = j := by
  refine ⟨fun h => ?_,congrArg _⟩
  have he := congrArg BitVec.toNat h
  rwa [word_toNat_of_lt hi,word_toNat_of_lt hj] at he

theorem near_run (h : Query c m S N P q) (ha : m.loc 21 = word w a)
    (hi : a+1 < retained n d S.k) {i : Fin n} (hid : m.data (a+1) = word w i.val)
    {k : ℕ} (hkind : k = 1 ∨ k = 2) (ht : m.data a = word w k) :
    ∃ t, Steps c hop m t (hopTime d S.k) ∧ Front m t 20 (edge S n) ∧
      t.loc 20 = (if S.answers (P i) q then word w (i.val+1) else 0) ∧
      t.loc 21 = (if S.answers (P i) q then 0 else
        if k = 1 then 0 else word w (a+stride d S.k)) := by
  classical
  have fit := h.small
  have ha' : a+1 < edge S n := hi.trans_le h.reserve
  have ht0 : tag.eval m ≠ 0 := by
    rw [h.tag_read ha (by omega),ht]; exact word_ne (by omega) (by omega)
  obtain ⟨s,hs,hk,hin,_,hm⟩ := prep_run h ha hi hid
  have hq := h.frame hk (by decide)
  have hcut : isCut.eval s = 0 := by
    rw [isCut,mux_eq,hq.tag_read ((hk.loc _ (by decide)).trans ha) (by omega),
      hk.data _ (by omega),ht,nat_eval,if_neg,zero_eq]
    exact mt (word_eq_iff (by omega : k < modulus w) fit).mp (by omega)
  obtain ⟨t,hr,hf,hv⟩ := check_run hin (a := 5) hm (by decide)
  have hg := hk.trans hf (by decide) (Nat.le_add_right ..)
  have g := h.frame hg (by decide)
  have ans : t.loc 64 ≠ 0 ↔ S.answers (P i) q := by simpa only [Setup.answers,Nat.cast_ofNat] using hv
  have res : pickId.eval t = if S.answers (P i) q then word w (i.val+1) else 0 := by
    rw [pickId,mux_eq,var_eval,zero_eq,add_eval,g.id_read ((hg.loc _ (by decide)).trans ha) hi,
      hg.data _ ha',hid,nat_eval,word_add]
    split <;> grind
  let u := t.set 20 (pickId.eval t)
  have hu : Front m u 20 (edge S n) := (hg.mono (by decide : 20 ≤ 60) le_rfl).save 20 _ (by decide)
  have gu := h.frame hu (by decide)
  have hu' : u.loc 21 = word w a := (Store.other _ 20 21 _ (by decide)).trans ((hg.loc _ (by decide)).trans ha)
  have cur : resume.eval u = if S.answers (P i) q then 0 else
      if k = 1 then 0 else word w (a+stride d S.k) := by
    rw [resume,mux_eq,mux_eq,var_eval,zero_eq,gu.tag_read hu' (by omega),hu.data _ (by omega),ht,
      nat_eval,gu.left_read hu',show u.loc 64 = _ from Store.other t 20 64 _ (by decide)]
    have hk' := word_eq_iff (by omega : k < modulus w) (by omega : 1 < modulus w)
    split <;> grind
  have h1 := Run.assign c t 20 pickId (by decide)
  have h2 := Run.assign c u 21 resume (by decide)
  have branchRun := Steps.no (a := cutStep) (by decide) hcut (hr.seq (h1.seq h2)).steps
  have run := Steps.yes (b := Asm.assign 21 0) (by decide) ht0 (hs.seq branchRun)
  have bound := (numerical_time h.valid.hd h.valid.hk).2.1
  exact ⟨_,run.weaken (by unfold hopTime; omega),hu.save 21 _ (by decide),
    (Store.other _ 21 20 _ (by decide)).trans ((Store.here ..).trans res),(Store.here ..).trans cur⟩

theorem cut_run (h : Query c m S N P q) (ha : m.loc 21 = word w a) (hz : m.loc 20 = 0)
    (hi : a+stride d S.k ≤ retained n d S.k) {i : Fin n} (hid : m.data (a+1) = word w i.val)
    (ht : m.data a = word w 3) (hp : m.data (a+2) = word w r)
    {hw : 10*digits d S.k ≤ w} (seed : (S.sampleCodec hw).read m.data (a+3) = ω) :
    ∃ t, Steps c hop m t (hopTime d S.k) ∧ Front m t 20 (edge S n) ∧ t.loc 20 = 0 ∧
      t.loc 21 = word w (if S.paint (P i) ω q then r else a+stride d S.k) := by
  have fit := h.small
  have hsi : 3 ≤ stride d S.k := Nat.le_add_right _ _
  have hb := h.reserve
  have ht0 : tag.eval m ≠ 0 := by
    rw [h.tag_read ha (by omega),ht]; exact word_ne (by decide) fit
  obtain ⟨s,hs,hk,hin,h62,_⟩ := prep_run h ha (by omega) hid
  have hq := h.frame hk (by decide)
  have hcut : isCut.eval s ≠ 0 := by
    rw [isCut,mux_eq,hq.tag_read ((hk.loc _ (by decide)).trans ha) (by omega),hk.data _ (by omega),
      ht,nat_eval,if_pos rfl,nat_eval]; exact word_ne (n := 1) (by decide) (by omega)
  have end' : a+3+sampleWords d S.k ≤ edge S n := by unfold stride at hi; omega
  have hd : Seeded s S (edge S n) ω :=
    ⟨a+3,h62,end',hw,(read_frame _ (fun i _ he => hk.data i (by omega))).trans seed⟩
  obtain ⟨t,hr,hf,hv⟩ := paint_run hin h.lo hd hq.level h.fit
  have hg := hk.trans hf (by decide) le_rfl
  have g := h.frame hg (by decide)
  have he := (hg.loc _ (by decide)).trans ha
  have cur : descend.eval t = word w (if S.paint (P i) ω q then r else a+stride d S.k) := by
    rw [descend,mux_eq,var_eval,zero_eq,g.left_read he,get_eval,add_eval,var_eval,he,nat_eval,word_add,
      word_toNat_of_lt (n := a+2) (by have := g.toKernel.in_range; omega),hg.data _ (by omega),hp]
    split <;> grind
  have h1 := Run.assign c t 21 descend (by decide)
  have branchRun := Steps.yes (b := nearStep) (by decide) hcut (hr.seq h1).steps
  have run := Steps.yes (b := Asm.assign 21 0) (by decide) ht0 (hs.seq branchRun)
  exact ⟨_,run.weaken (by unfold hopTime; omega),
    (hg.mono (by decide : 20 ≤ 60) le_rfl).save 21 _ (by decide),
    (Store.other _ 21 20 _ (by decide)).trans ((hg.loc _ (by decide)).trans hz),(Store.here ..).trans cur⟩

end NormANN.Asm
