import NormANN.SeedCode
namespace NormANN.Asm
open WordRam Exp Wide
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

def mergeSigns := (assign 74 (var 74*var 100)).seq
  ((assign 75 (var 75*var 101)).seq (assign 76 (mux .eq (var 92) 0 0 (var 76))))
def oneLevel := selectTape.seq (scaleCode.seq (marks.seq mergeSigns))
def levelTime (d u : ℕ) := 2+(scaleTime d u+((2+duration d 2)+3))

variable {c : Context d w} {m t : Store w} {S : Setup d} {N : John d} {x z : Tuple d} {ω : S.Coins}

theorem merge_run (c : Context d w) (m : Store w) :
    ∃ t, Run c mergeSigns m t 3 ∧ Keep m t 74 ∧ t.loc 74 = m.loc 74*m.loc 100 ∧
      t.loc 75 = m.loc 75*m.loc 101 ∧ (t.loc 76 ≠ 0 ↔ m.loc 76 ≠ 0 ∧ m.loc 92 ≠ 0) := by
  let s := m.set 74 (m.loc 74*m.loc 100)
  let t := s.set 75 (m.loc 75*m.loc 101)
  let a := if m.loc 92 = 0 then 0 else m.loc 76
  have h1 := Run.set c m 74 (var 74*var 100) (m.loc 74*m.loc 100) (by decide) rfl
  have h2 := Run.set c s 75 (var 75*var 101) (m.loc 75*m.loc 101) (by decide) (by
    unfold s; rw [mul_eval,var_eval,var_eval,Store.other _ 74 75 _ (by decide),Store.other _ 74 101 _ (by decide)])
  have h3 := Run.set c t 76 (mux .eq (var 92) 0 0 (var 76)) a (by decide) (by
    unfold t s
    simp only [eval,Comparison.test,beq_iff_eq,Store.other _ 75 92 _ (by decide),
      Store.other _ 74 92 _ (by decide),Store.other _ 75 76 _ (by decide),Store.other _ 74 76 _ (by decide)]
    rfl)
  have run := h1.seq (h2.seq h3)
  refine ⟨_,run,((Keep.set m 74 _ (by decide : 74 ≤ (74:Slot).val)).save 75 _ (by decide)).save 76 _ (by decide),?_,?_,?_⟩
  · rw [Store.other _ 76 74 _ (by decide),Store.other _ 75 74 _ (by decide),Store.here]
  · rw [Store.other _ 76 75 _ (by decide),Store.here]
  · rw [Store.here]; unfold a; split <;> grind

def answersAt (w : ℕ) (S : Setup d) (x z : Tuple d) (ω : S.Coins) (i : Fin (levels d)) :=
  solver w S x z i (ω.1 i)
def actualBit (w : ℕ) (S : Setup d) (x z : Tuple d) (ω : S.Coins) (i : Fin (levels d)) :=
  product (signs (u := digits d S.k) w (fun j => ω.2 (i,j)) ((answersAt w S x z ω i).getD 0))
def zeroBit (w : ℕ) (S : Setup d) (ω : S.Coins) (i : Fin (levels d)) :=
  product (signs (u := digits d S.k) w (fun j => ω.2 (i,j)) 0)

structure Paint (c : Context d w) (m : Store w) (S : Setup d) (N : John d)
    (x z : Tuple d) (b : ℕ) (ω : S.Coins) : Prop extends
    Inputs c m S N x z (b+3*d) b, Layout c m b, Seeded m S b ω where
  denom : read5 (bank 65) m = den w S x z
  levels : m.loc 6 = word w (NormANN.levels d)

theorem Paint.frame (h : Paint c m S N x z b ω) (g : Front m t n q) (hn : 74 ≤ n) (hq : b ≤ q) :
    Paint c t S N x z b ω :=
  ⟨h.toInputs.frame g (by omega) hq,h.toLayout.frame g hn,h.toSeeded.frame g (by omega) hq,
    ((g.mono hn le_rfl).bank (by decide) (by decide)).trans h.denom,(g.loc _ (by change 6 < n; omega)).trans h.levels⟩

theorem level_run (h : Paint c m S N x z b ω)
    (i : Fin (levels d)) (hi : m.loc 70 = word w i.val) :
    let u := digits d S.k
    ∃ t, Run c oneLevel m t (levelTime d u) (scaleCalls d u) ∧ Front m t 74 b ∧
      t.loc 74 = m.loc 74*actualBit w S x z ω i ∧ t.loc 75 = m.loc 75*zeroBit w S ω i ∧
      (t.loc 76 ≠ 0 ↔ m.loc 76 ≠ 0 ∧ (answersAt w S x z ω i).isNone = false) := by
  obtain ⟨s,hs,hg,⟨a,hp,ha,ht⟩,q,hq,hl,hth⟩ := select_run h.ready h.cap h.toSeeded h.levels i hi
  have g := h.frame (hg.front b) (by decide) le_rfl
  have he : Eval c s S N x z (b+3*d) b i := ⟨g.toInputs,g.denom,(hg.loc _ (by decide)).trans hi⟩
  obtain ⟨t,hr,hk,hv⟩ := scale_run he g.toLayout (ω.1 i) ht ha hp
  have g' := g.frame hk (by decide) le_rfl
  obtain ⟨l,hm,hk',h1,h2⟩ := marks_run g'.ready g'.cap g'.toLayout hv (hth.frame hk hl)
    ((hk.loc _ (by decide)).trans hq) hl
  obtain ⟨v,hh,hv',ha',hb',hc'⟩ := merge_run c l
  have run := hs.seq (hr.seq (hm.seq hh))
  rw [zero_add] at run
  have hf := ((hg.front b).trans hk (by decide) le_rfl).keep hk' (by decide)
  refine ⟨_,run,(hf.mono (by decide : 74 ≤ 77) le_rfl).keep hv' le_rfl,?_,?_,?_⟩
  · rw [ha',hf.loc _ (by decide),h1]; rfl
  · rw [hb',hf.loc _ (by decide),h2]; rfl
  · rw [hc',hf.loc _ (by decide),hk'.loc _ (by decide)]
    change solved t b (answersAt w S x z ω i) at hv
    cases ho : answersAt w S x z ω i with
    | none =>
      rw [ho,solved] at hv
      simp [hv]
    | some y =>
      rw [ho,solved] at hv
      exact and_congr_right fun _ => iff_of_true hv.1 rfl

end NormANN.Asm
