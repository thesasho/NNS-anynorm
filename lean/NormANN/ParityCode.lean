import NormANN.OneLevel
namespace NormANN.Asm
open WordRam Exp Wide
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

def parityInit := (assign 74 1).seq ((assign 75 1).seq (assign 76 1))
def accumulate := parityInit.seq (times 70 (var 6) oneLevel)
def lastBit := nonneg (var 4) (mux .eq (var 76) 0 (var 75) (var 74)) 1 0
def parity := accumulate.seq (assign 64 lastBit)
def parityTime (d u : ℕ) := 3+duration (levels d) (levelTime d u)+1
def parityCalls (d u : ℕ) := levels d*scaleCalls d u

variable {c : Context d w} {m t : Store w} {S : Setup d} {N : John d} {x z : Tuple d} {ω : S.Coins}

theorem parity_init (c : Context d w) (m : Store w) (hw : 0 < w) :
    ∃ s, Run c parityInit m s 3 ∧ Keep m s 74 ∧ s.loc 74 = 1 ∧ s.loc 75 = 1 ∧ s.loc 76 ≠ 0 := by
  have h1 := Run.set c m 74 1 1 (by decide) rfl
  have h2 := Run.set c (m.set 74 1) 75 1 1 (by decide) rfl
  have h3 := Run.set c ((m.set 74 1).set 75 1) 76 1 1 (by decide) rfl
  have run := h1.seq (h2.seq h3)
  refine ⟨_,run,((Keep.set m 74 _ (by decide : 74 ≤ (74:Slot).val)).save 75 _ (by decide)).save 76 _ (by decide),?_,?_,?_⟩
  · rw [Store.other _ 76 74 _ (by decide),Store.other _ 75 74 _ (by decide),Store.here]
  · rw [Store.other _ 76 75 _ (by decide),Store.here]
  · rw [Store.here]; simp [Nat.ne_of_gt hw]

theorem Paint.counter (h : Paint c m S N x z b ω) (v : Word w) :
    Paint c (m.set 70 v) S N x z b ω := by
  have hk := Keep.set m 70 v (by decide : 70 ≤ (70:Slot).val)
  exact ⟨h.toInputs.frame (hk.front b) (by decide) le_rfl,
    ⟨(Store.other _ 70 71 _ (by decide)).trans h.read,
      (Store.other _ 70 72 _ (by decide)).trans h.acc,
      (Store.other _ 70 73 _ (by decide)).trans h.scratch,h.lo⟩,
    h.toSeeded.frame (hk.front b) (by decide) le_rfl,
    (bank_eq hk (by decide) (by decide)).trans h.denom,(hk.loc _ (by decide)).trans h.levels⟩

theorem accumulate_run (h : Paint c m S N x z b ω) (hl : levels d < modulus w) :
    let u := digits d S.k
    ∃ t, Run c accumulate m t (3+duration (levels d) (levelTime d u)) (parityCalls d u) ∧ Front m t 70 b ∧
      t.loc 74 = product (actualBit w S x z ω) ∧ t.loc 75 = product (zeroBit w S ω) ∧
      (t.loc 76 ≠ 0 ↔ ∀ i, (answersAt w S x z ω i).isNone = false) := by
  let u := digits d S.k
  let f := actualBit w S x z ω
  let g := zeroBit w S ω
  let ok := fun i => (answersAt w S x z ω i).isNone = false
  let I := fun i (s : Store w) => Front m s 70 b ∧ Paint c s S N x z b ω ∧
    s.loc 74 = partialProduct f i ∧ s.loc 75 = partialProduct g i ∧
    (s.loc 76 ≠ 0 ↔ ∀ a : Fin (levels d), a.val < i → ok a)
  obtain ⟨s,hs,hk,h1,h2,h3⟩ := parity_init c m h.ready.pos
  have init : I 0 (s.set 70 0) := by
    refine ⟨((hk.mono (by decide : 70 ≤ 74)).save 70 _ (by decide)).front _,
      (h.frame (hk.front b) le_rfl le_rfl).counter _,?_,?_,?_⟩
    · exact (Store.other _ 70 74 _ (by decide)).trans h1
    · exact (Store.other _ 70 75 _ (by decide)).trans h2
    · rw [Store.other _ 70 76 _ (by decide)]; exact ⟨fun _ _ h => by omega,fun _ => h3⟩
  have step (i : Fin (levels d)) (t : Store w) (ht : I i.val t) (hi : t.loc 70 = word w i.val) :
      ∃ l, Run c oneLevel t l (levelTime d u) (scaleCalls d u) ∧ l.loc 70 = word w i.val ∧
        I (i.val+1) (l.set 70 (word w (i.val+1))) := by
    obtain ⟨k,hl',hf,ha,hb,hz⟩ := level_run ht.2.1 i hi
    refine ⟨_,hl',(hf.loc _ (by decide)).trans hi,(ht.1.trans hf (by decide) le_rfl).save 70 _ (by decide),
      (ht.2.1.frame hf le_rfl le_rfl).counter _,?_,?_,?_⟩
    · rw [Store.other _ 70 74 _ (by decide),ha,ht.2.2.1,partial_step]
    · rw [Store.other _ 70 75 _ (by decide),hb,ht.2.2.2.1,partial_step]
    · rw [Store.other _ 70 76 _ (by decide),hz,ht.2.2.2.2]
      constructor
      · rintro ⟨hp,hq⟩ a ha
        by_cases e : a = i
        · subst a; exact hq
        · exact hp a (by omega)
      · exact fun hp => ⟨fun a ha => hp a (by omega), hp i (by omega)⟩
  obtain ⟨t,ht,hg,_,ha,hb,hz⟩ := Run.times c s (levels d) (levelTime d u) (scaleCalls d u)
    70 (var 6) oneLevel hl (by decide) I init (fun _ _ g => g.2.1.levels) step
  rw [full_product] at ha hb
  have run := hs.seq ht
  rw [zero_add] at run
  exact ⟨_,run,hg,ha,hb,hz.trans ⟨fun hp i => hp i i.isLt,fun hp i _ => hp i⟩⟩

theorem parity_run (h : Paint c m S N x z b ω) (hl : levels d < modulus w) :
    let u := digits d S.k
    ∃ t, Run c parity m t (parityTime d u) (parityCalls d u) ∧ Front m t 64 b ∧
      (t.loc 64 ≠ 0 ↔ S.paint z ω x) := by
  obtain ⟨s,hs,hk,h1,h2,h3⟩ := accumulate_run h hl
  have ht := Run.assign c s 64 lastBit (by decide)
  refine ⟨_,hs.seq ht,(hk.mono (by decide : 64 ≤ 70) le_rfl).save 64 _ (by decide),?_⟩
  have he : (mux .eq (var 76) 0 (var 75) (var 74)).eval s =
      if s.loc 76 = 0 then s.loc 75 else s.loc 74 := by
    simp only [eval,Comparison.test,beq_iff_eq]; rfl
  rw [Store.here,lastBit,nonneg_eval,he,h1,h2,var_eval,hk.loc _ (by decide),h.ready.width]
  apply (flag_true h.ready.pos _).trans
  rw [← color_eq h.valid h.cap h.bw x z ω h.toInputs.rep]
  let f := answersAt w S x z ω
  have eq : s.loc 76 = 0 ↔ ∃ i, (f i).isNone := by
    rw [← not_ne_iff,h3,not_forall]
    simp only [f,Bool.not_eq_false]
  unfold color allScales
  dsimp only
  by_cases hf : ∃ i, (f i).isNone
  · erw [if_pos (eq.mpr hf),if_pos hf]; rfl
  · erw [if_neg (mt eq.mp hf),if_neg hf]; rfl

end NormANN.Asm
