import NormANN.Split
namespace NormANN.Asm
open WordRam Exp
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

def heavy := mux .le (2*var 34) (var 22) 1 0
def balanced := mux .le (4096*var 34) (4095*var 22)
  (mux .le (4096*var 35) (4095*var 22) 3 0) 0
def acceptCenter := (assign 35 0).seq (assign 32 2)
def tryCut := (scanLeft true).seq (scanRight.seq (assign 32 balanced))
def decideRule := (scanLeft false).seq (branch heavy acceptCenter tryCut)
def decisionTime (d k sz : ℕ) := 3*passTime d k sz+4

def ruleTag {S : Setup d} : S.Rule n → ℕ
  | .center _ => 2
  | .cut _ _ => 3
def ruleId {S : Setup d} : S.Rule n → Fin n
  | .center z | .cut z _ => z
def SeedIn (m : Store w) (S : Setup d) (a : ℕ) : S.Rule n → Prop
  | .center _ => True
  | .cut _ ω => ∃ hw, (S.sampleCodec hw).read m.data (a+3) = ω

structure SplitData (m : Store w) (S : Setup d) (P : Fin n → Tuple d) (X : Group n)
    (a dst : ℕ) (r : S.Rule n) : Prop where
  tag : m.loc 32 = word w (ruleTag r)
  id : m.loc 33 = word w (ruleId r).val
  left : m.loc 34 = word w (S.child P X r false).card
  right : m.loc 35 = word w (S.child P X r true).card
  packedL : Packed m dst (ids (S.child P X r false))
  packedR : Packed m (dst+(S.child P X r false).card) (ids (S.child P X r true))
  seed : SeedIn m S a r

def Chosen (m : Store w) (S : Setup d) (P : Fin n → Tuple d) (X : Group n)
    (a dst : ℕ) : Option (S.Rule n) → Prop
  | none => m.loc 32 = 0
  | some r => SplitData m S P X a dst r

variable {m t : Store w} {c : Context d w} {S : Setup d} {N : John d} {P : Fin n → Tuple d}
    {X : Group n} {z : Fin n} {ω : S.Coins}

theorem Exp.le_eval (m : Store w) (e f g h : Exp) (x y : ℕ)
    (he : e.eval m = word w x) (hf : f.eval m = word w y)
    (hx : x < modulus w) (hy : y < modulus w) :
    (mux .le e f g h).eval m = if x ≤ y then g.eval m else h.eval m := by
  simp only [eval,Comparison.test,he,hf,word_toNat_of_lt hx,word_toNat_of_lt hy,decide_eq_true_eq]

theorem heavy_test (h : Candidate c m S N P X a src dst z ω) (hx : X.Nonempty)
    (he : m.loc 34 = word w (survivors S P X z).card) :
    heavy.eval m ≠ 0 ↔ S.Heavy P X z := by
  have hc := h.toBuilder.ids_fit X
  have hl : (survivors S P X z).card ≤ X.card := Finset.card_le_card (Setup.child_subset ..)
  rw [heavy,le_eval m (2*var 34) (var 22) 1 0 (2*(survivors S P X z).card) X.card
    (by rw [mul_eval,nat_eval,var_eval,he,word_mul]) h.length (by omega) (by omega),heavy_iff hx]
  split
  next hh => exact iff_of_true (word_ne (w := w) (n := 1) (by decide) (by have := hx.card_pos; omega)) hh
  next hh => exact iff_of_false (fun hn => hn rfl) hh

theorem cut_test (h : Candidate c m S N P X a src dst z ω) (hx : X.Nonempty)
    (hl : m.loc 34 = word w (S.child P X (.cut z ω) false).card)
    (hr : m.loc 35 = word w (S.child P X (.cut z ω) true).card) :
    balanced.eval m = if Balanced (fun i : X => S.paint (P z) ω (P i.val)) then word w 3 else 0 := by
  have hc := h.toBuilder.ids_fit X
  have hs := Setup.children P X (Setup.Rule.cut (S := S) z ω)
  have he : (4095*var 22).eval m = word w (4095*X.card) := by
    rw [mul_eval,nat_eval,var_eval,h.length,word_mul]
  rw [balanced,le_eval _ _ _ _ _ (4096*(S.child P X (.cut z ω) false).card) _
      (by rw [mul_eval,nat_eval,var_eval,hl,word_mul]) he (by omega) (by omega),
    le_eval _ _ _ _ _ (4096*(S.child P X (.cut z ω) true).card) _
      (by rw [mul_eval,nat_eval,var_eval,hr,word_mul]) he (by omega) (by omega)]
  simp only [balanced_iff hx,ite_and]; rfl

theorem try_cut_run (h : Candidate c m S N P X a src dst z ω) (hx : X.Nonempty) :
    let k := passTime d S.k X.card
    ∃ t, Steps c tryCut m t (k+(k+1)) ∧ Writes m t 32 (arena n d S.k) (span dst X.card) ∧
      Chosen t S P X a dst (if Balanced (fun i : X => S.paint (P z) ω (P i.val))
        then some (.cut z ω) else none) := by
  let L := S.child P X (.cut z ω) false
  let R := S.child P X (.cut z ω) true
  have he : X.filter (fun i => judgePred S P z ω true false i) = L := cut_filter S P X z ω false
  obtain ⟨s,hs,hk,hp,hl⟩ := left_pass h true he
  obtain ⟨t,ht,hg,hq,hr⟩ := right_pass (h.preserve hk le_rfl) hl
  have hh : L.card + R.card ≤ X.card := Setup.children ..
  have hv := hk.trans (hg.mono le_rfl (B := span dst X.card) (by
    change ∀ i, span (dst+L.card) R.card i → _
    unfold span; intros; omega)) (by decide)
  have g := h.preserve hv le_rfl
  have hl' := (hg.loc _ (by decide)).trans hl
  have hb := cut_test g hx hl' hr
  have h3 := Run.set c t 32 balanced _ (by decide) hb
  have run := hs.seq (ht.seq h3.steps)
  have hk' : Packed t dst (ids L) := hp.frame (fun i hi hi' => by
    rw [ids_length] at hi'
    have := h.seg.end2
    exact hg.data _ (by omega) (fun hg => (not_lt.mpr hg.1) hi'))
  refine ⟨_,run,(hv.mono (by decide : 32 ≤ 34) (fun _ h => h)).save 32 _ (by decide),?_⟩
  split
  next hy =>
    refine ⟨?_,(Store.other _ 32 33 _ (by decide)).trans g.candidate,
      (Store.other _ 32 34 _ (by decide)).trans hl',(Store.other _ 32 35 _ (by decide)).trans hr,
      hk',hq,g.seed⟩
    rw [Store.here]; rfl
  next hy =>
    rw [Chosen,Store.here]

theorem decide_run (h : Candidate c m S N P X a src dst z ω) (hx : X.Nonempty) :
    ∃ t, Steps c decideRule m t (decisionTime d S.k X.card) ∧
      Writes m t 32 (arena n d S.k) (span dst X.card) ∧ Chosen t S P X a dst (S.test P X z ω) := by
  have he : X.filter (fun i => judgePred S P z ω false false i) = survivors S P X z := by
    rw [← center_filter]; ext i; simp [judgePred]
  obtain ⟨s,hs,hk,hp,hl⟩ := left_pass h false he
  have g := h.preserve hk le_rfl
  have htest := heavy_test g hx hl
  rw [Setup.test]
  by_cases heavy' : S.Heavy P X z
  · rw [if_pos heavy']
    have h1 := Run.set c s 35 0 0 (by decide) rfl
    have h2 := Run.set c (s.set 35 0) 32 2 (word w 2) (by decide) rfl
    have hy := Steps.yes (b := tryCut) (by decide) (htest.mpr heavy') (h1.seq h2).steps
    have run := hs.seq hy
    refine ⟨_,run.weaken (by unfold decisionTime; omega),
      ((hk.mono (by decide : 32 ≤ 34) (fun _ h => h)).save 35 _ (by decide)).save 32 _ (by decide),
      Store.here ..,?_,?_,?_,hp,?_,trivial⟩
    · rw [Store.other _ 32 33 _ (by decide),Store.other _ 35 33 _ (by decide)]; exact g.candidate
    · rw [Store.other _ 32 34 _ (by decide),Store.other _ 35 34 _ (by decide)]; exact hl
    · rw [Store.other _ 32 35 _ (by decide),Store.here,center_empty]; rfl
    · rw [center_empty]; intro i hi; simp at hi
  · rw [if_neg heavy']
    have hn : heavy.eval s = 0 := by by_contra he; exact heavy' (htest.mp he)
    obtain ⟨t,ht,hg,hv⟩ := try_cut_run g hx
    have run := hs.seq (Steps.no (a := acceptCenter) (by decide) hn ht)
    exact ⟨_,run.weaken (by unfold decisionTime; omega),
      (hk.mono (by decide : 32 ≤ 34) (fun _ h => h)).trans hg le_rfl,hv⟩

end NormANN.Asm
