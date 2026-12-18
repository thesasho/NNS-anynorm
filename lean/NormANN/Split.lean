import NormANN.Judge
namespace NormANN.Asm
open WordRam Exp
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

def partitionIds (dst : Exp) (cut side : Bool) :=
  scatter dst (judgeCode cut) (want side)

def scanLeft (cut : Bool) := (partitionIds (var 21) cut false).seq
  (assign 34 (var 44-var 21))
def scanRight := (partitionIds (var 21+var 34) true true).seq
  (assign 35 (var 44-(var 21+var 34)))

def passTime (d k sz : ℕ) := scatterTime sz (judgeTime d k) + 1

variable {m t : Store w} {c : Context d w} {S : Setup d} {N : John d} {P : Fin n → Tuple d}
    {X Y : Group n} {z : Fin n} {ω : S.Coins} {hw : 10*digits d S.k ≤ w}

structure Candidate (c : Context d w) (m : Store w) (S : Setup d) (N : John d)
    (P : Fin n → Tuple d) (X : Group n) (a src dst : ℕ) (z : Fin n) (ω : S.Coins) : Prop
    extends Task c m S N P X a src dst where
  candidate : m.loc 33 = word w z.val
  seed : ∃ hw, (S.sampleCodec hw).read m.data (a+3) = ω

theorem Candidate.preserve (h : Candidate c m S N P X a src dst z ω)
    (g : Writes m t k (arena n d S.k) (span dst X.card)) (hk : 34 ≤ k) :
    Candidate c t S N P X a src dst z ω := by
  obtain ⟨hw,he⟩ := h.seed
  refine ⟨h.toTask.frame (g.mono le_rfl (fun _ ha => Or.inr ha)) (by omega),
    (g.loc 33 (by change 33 < k; omega)).trans h.candidate,hw,?_⟩
  have hi := h.upper
  have hb := h.reserve
  have hl := h.seg.low'
  unfold stride at hi
  exact (read_frame _ (fun j _ hj => g.data j (by omega) (by unfold span; omega))).trans he

theorem partition_run (h : Candidate c m S N P X a src dst z ω)
    (cut side : Bool) (he : X.filter (fun i => judgePred S P z ω cut side i) = Y)
    (e : Exp) (sm : e.Small) (hd : e.eval m = word w p)
    (lo : dst ≤ p) (hi : p+Y.card ≤ dst+X.card) :
    ∃ t, Steps c (partitionIds e cut side) m t (scatterTime X.card (judgeTime d S.k)) ∧
      Writes m t 44 (arena n d S.k) (span p Y.card) ∧ Packed t p (ids Y) ∧
      t.loc 44 = word w (p+Y.card) := by
  obtain ⟨hw,hs⟩ := h.seed
  subst Y
  have hj := judge_ok h.toBuilder h.root h.candidate h.upper hs (h.seg.low'.trans lo)
  have hsep := h.seg.sep
  exact scatter_run (f := judgePred S P z ω cut side)
    (by cases side <;> decide) sm (hj _ cut side) h.toBuilder.top h.idsAt h.seg.end1
    (by rw [h.openData]; omega) (hi.trans h.seg.end2) (by omega) hd h.first h.length

theorem left_pass (h : Candidate c m S N P X a src dst z ω)
    (cut : Bool) (he : X.filter (fun i => judgePred S P z ω cut false i) = Y) :
    ∃ t, Steps c (scanLeft cut) m t (passTime d S.k X.card) ∧
      Writes m t 34 (arena n d S.k) (span dst X.card) ∧ Packed t dst (ids Y) ∧
      t.loc 34 = word w Y.card := by
  have hle : Y.card ≤ X.card := by rw [← he]; exact Finset.card_filter_le ..
  obtain ⟨s,hs,hk,hp,hv⟩ := partition_run h cut false he (var 21) (by decide) h.second le_rfl (by omega)
  have hf : dst < modulus w := by have := h.seg.end2; have := h.toBuilder.end_fit; omega
  have hr := Run.set c s 34 (var 44-var 21) (word w Y.card) (by decide) (by
    rw [sub_eval,var_eval,hv,var_eval,hk.loc _ (by decide),h.second,
      word_sub _ _ hf (by omega),Nat.add_sub_cancel_left])
  have run := hs.seq hr.steps
  refine ⟨_,run,?_,hp,Store.here ..⟩
  exact (hk.mono (by decide : 34 ≤ 44) (by unfold span; intros; omega)).save 34 _ (by decide)

theorem right_pass (h : Candidate c m S N P X a src dst z ω)
    (hl : m.loc 34 = word w (S.child P X (.cut z ω) false).card) :
    let l := (S.child P X (.cut z ω) false).card
    let R := S.child P X (.cut z ω) true
    ∃ t, Steps c scanRight m t (passTime d S.k X.card) ∧
      Writes m t 35 (arena n d S.k) (span (dst+l) R.card) ∧ Packed t (dst+l) (ids R) ∧
      t.loc 35 = word w R.card := by
  let L := S.child P X (.cut z ω) false
  let R := S.child P X (.cut z ω) true
  have hh : L.card+R.card ≤ X.card := Setup.children ..
  have he : X.filter (fun i => judgePred S P z ω true true i) = R :=
    cut_filter S P X z ω true
  have hd := add_ptr m h.second hl
  obtain ⟨s,hs,hk,hp,hv⟩ := partition_run h true true he (var 21+var 34) (by decide)
    (p := dst+L.card) hd (by omega) (by omega)
  have hf : dst+L.card < modulus w := by have := h.seg.end2; have := h.toBuilder.end_fit; omega
  have hr := Run.set c s 35 (var 44-(var 21+var 34)) (word w R.card) (by decide) (by
    rw [sub_eval,var_eval,hv,add_ptr s ((hk.loc _ (by decide)).trans h.second)
      ((hk.loc _ (by decide)).trans hl),word_sub _ _ hf (by omega),Nat.add_sub_cancel_left])
  exact ⟨_,hs.seq hr.steps,(hk.mono (by decide : 35 ≤ 44) (fun _ h => h)).save 35 _ (by decide),hp,Store.here ..⟩

end NormANN.Asm
