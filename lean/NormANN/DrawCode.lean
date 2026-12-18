import NormANN.Mask
namespace NormANN.Asm
open WordRam Exp
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def readDraw := (random 40 (var 30)).seq (assign 41 (var 40 % var 25))
def inRange := mux .lt (var 41) (var 22) 1 0
def selectInit := (assign 33 (get (var 20+var 41))).seq ((assign 55 (var 30+1)).seq (assign 56 (var 17+3)))
def selectCode := selectInit.seq (copySeed.seq decideRule)
def drawCode := readDraw.seq (branch inRange selectCode (assign 32 0))
def selectTime (d k s : ℕ) := 3+(duration (sampleWords d k) 2+decisionTime d k s)
def drawTime (d k s : ℕ) := 2+(1+selectTime d k s)
def drawSpan (d k : ℕ) := 1+sampleWords d k

structure RandomAt (c : Context d w) (S : Setup d) (j : ℕ) (ω : S.Draw n) : Prop where
  bound : j+drawSpan d S.k ≤ c.l.random
  bits : ω.1.val = (c.ρ (word w j)).toNat % 2^Nat.clog 2 n
  seed : ∃ hw, (S.sampleCodec hw).get c.ρ (j+1) = ω.2

variable {m t : Store w} {c : Context d w} {S : Setup d} {N : John d} {P : Fin n → Tuple d}
    {X : Group n} {ω : S.Draw n}

theorem read_draw (h : Task c m S N P X a src dst) (hx : X.Nonempty)
    (hm : m.loc 25 = word w (2^Nat.clog 2 X.card)) (hp : m.loc 30 = word w j)
    (hd : RandomAt c S j ω) :
    let i := (low (Nat.clog 2 X.card) ω.1).val
    ∃ t, Steps c readDraw m t 2 ∧ Keep m t 40 ∧ t.loc 41 = word w i ∧
      (inRange.eval t ≠ 0 ↔ i < X.card) := by
  let i := (low (Nat.clog 2 X.card) ω.1).val
  have hb := hd.bound
  unfold drawSpan at hb
  have fit := h.fitR
  have hr := Run.random c m 40 (var 30) (by decide) (by
    rw [var_eval,hp,word_toNat_of_lt (by omega)]; omega)
  rw [var_eval,hp] at hr
  let s := m.set 40 (c.ρ (word w j))
  let t := s.set 41 (word w i)
  have hf := h.toBuilder.ids_fit X
  have hh := mask_fit hx.card_pos hf
  have hk : Keep m t 40 := (Keep.set m 40 _ (by decide : 40 ≤ (40:Slot).val)).save 41 _ (by decide)
  have he : i = (c.ρ (word w j)).toNat % 2^Nat.clog 2 X.card := by
    unfold i low; dsimp only; rw [hd.bits,Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (Nat.clog_mono_right 2
      (by simpa using Finset.card_le_univ X : X.card ≤ n)))]
  have h1 := Run.set c s 41 (var 40%var 25) (word w i) (by decide) (by
    unfold s; rw [mod_eval,var_eval,var_eval,Store.here,Store.other _ 40 25 _ (by decide),hm,unsignedMod,
      word_toNat_of_lt hh,he])
  have run := hr.seq h1
  refine ⟨_,run.steps,hk,Store.here ..,?_⟩
  have hi : i < modulus w := (low (Nat.clog 2 X.card) ω.1).isLt.trans hh
  have hlt : 1 < modulus w := by have := hx.card_pos; omega
  have h22 := (hk.loc _ (by decide)).trans h.length
  have h41 : t.loc 41 = word w i := Store.here ..
  have e : inRange.eval t = if i < X.card then word w 1 else 0 := by
    simp only [inRange,eval,Comparison.test,h22,h41,word_toNat_of_lt hi,
      word_toNat_of_lt (show X.card < modulus w by omega),decide_eq_true_eq]; rfl
  change inRange.eval t ≠ 0 ↔ i < X.card
  rw [e]; split
  next h => exact iff_of_true (word_ne (by decide) hlt) h
  next h => exact iff_of_false (fun hn => hn rfl) h

theorem select_run' (h : Task c m S N P X a src dst) (hx : X.Nonempty) (hp : m.loc 30 = word w j)
    (hd : RandomAt c S j ω) (i : Fin X.card) (hi : m.loc 41 = word w i.val) :
    let z := (X.orderIsoOfFin rfl i).val
    ∃ t, Steps c selectCode m t (selectTime d S.k X.card) ∧
      Writes m t 32 (arena n d S.k) (trialRegion d S.k a dst X.card) ∧
      Chosen t S P X a dst (S.test P X z ω.2) := by
  let z := (X.orderIsoOfFin rfl i).val
  let x := m.set 33 (word w z.val)
  let y := x.set 55 (word w (j+1))
  let s := y.set 56 (word w (a+3))
  have hx' : Keep m x 33 := Keep.set m 33 _ (by decide)
  have hy : Keep m y 33 := hx'.save 55 _ (by decide)
  have hs : Keep m s 33 := hy.save 56 _ (by decide)
  have h1 := Run.set c m 33 (get (var 20+var 41)) (word w z.val) (by decide) (by
    rw [read_ptr m h.first hi (by have := h.seg.end1; have := h.toBuilder.end_fit; omega)]
    exact h.idsAt.get i)
  have h2 := Run.set c x 55 (var 30+1) (word w (j+1)) (by decide)
    (by rw [add_eval,var_eval,hx'.loc _ (by decide),hp,nat_eval,word_add])
  have h3 := Run.set c y 56 (var 17+3) (word w (a+3)) (by decide)
    (by rw [add_eval,var_eval,hy.loc _ (by decide),h.root,nat_eval,word_add])
  obtain ⟨hw,hseed⟩ := hd.seed
  have hu := h.upper; unfold stride at hu
  have hb := hd.bound; unfold drawSpan at hb
  obtain ⟨l,hl,hk,he⟩ := copy_sample c s S hw ((hs.loc _ (by decide)).trans h.size)
    (a := j+1) (b := a+3) ((Store.other y 56 55 _ (by decide)).trans (Store.here ..)) (Store.here ..)
    (by rw [h.openData]; omega) (by have := h.toBuilder.top; have := h.reserve; omega)
    (by omega) h.fitR.le
  have hg : Writes m l 33 (arena n d S.k) (trialRegion d S.k a dst X.card) :=
    ((hs.front _).writes _).trans ((hk.writes _).mono le_rfl (fun _ h => Or.inl h)) (by decide)
  have hi' : l.loc 33 = word w z.val := by
    rw [hk.loc _ (by decide)]
    unfold s y x
    rw [Store.other _ 56 33 _ (by decide),Store.other _ 55 33 _ (by decide),Store.here]
  have g : Candidate c l S N P X a src dst z ω.2 :=
    ⟨h.frame hg (by decide),hi',hw,he.trans hseed⟩
  obtain ⟨v,hv,hf,ho⟩ := decide_run g hx
  have run := (h1.seq (h2.seq h3)).steps.seq (hl.steps.seq hv)
  exact ⟨_,run,(hg.mono (by decide : 32 ≤ 33) (fun _ h => h)).trans
    (hf.mono le_rfl (fun _ h => Or.inr h)) le_rfl,ho⟩

theorem draw_run (h : Task c m S N P X a src dst) (hx : X.Nonempty)
    (hm : m.loc 25 = word w (2^Nat.clog 2 X.card)) (hp : m.loc 30 = word w j)
    (hd : RandomAt c S j ω) :
    ∃ t, Steps c drawCode m t (drawTime d S.k X.card) ∧
      Writes m t 32 (arena n d S.k) (trialRegion d S.k a dst X.card) ∧
      Chosen t S P X a dst (S.draw P X ω) := by
  obtain ⟨s,hs,hk,hi,he⟩ := read_draw h hx hm hp hd
  rw [Setup.draw,pick]
  split
  next hv =>
    obtain ⟨t,ht,hg,ho⟩ := select_run' (h.front (hk.front _) (by decide)) hx
      ((hk.loc _ (by decide)).trans hp) hd ⟨_,hv⟩ hi
    have run := hs.seq (Steps.yes (b := Asm.assign 32 0) (by decide) (he.mpr hv) ht)
    exact ⟨_,run,(((hk.mono (by decide : 32 ≤ 40)).front _).writes _).trans hg le_rfl,ho⟩
  next hv =>
    have hn : inRange.eval s = 0 := by by_contra h; exact hv (he.mp h)
    have hr := Run.set c s 32 0 0 (by decide) rfl
    have run := hs.seq (Steps.no (a := selectCode) (by decide) hn hr.steps)
    exact ⟨_,run.weaken (by unfold drawTime selectTime; omega),
      (((hk.mono (by decide : 32 ≤ 40)).save 32 _ (by decide)).front _).writes _,Store.here ..⟩

end NormANN.Asm
