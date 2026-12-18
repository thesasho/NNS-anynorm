import NormANN.Axis
namespace NormANN.Asm
open WordRam Exp Wide
set_option maxRecDepth 4096

def center := (assign 151 0).seq (evaluateAt.seq
  ((assign 122 (var 160)).seq (assign 121 1)))
def attemptCode := center.seq (times 120 (var 1) axis)
def centerTime (d u : ℕ) := 1+(evalTime d u+(1+1))
def tryTime (d u : ℕ) := centerTime d u + duration d (axisTime d u)

variable {m : Store w} {c : Context d w} {S : Setup d} {N : John d} {x z : Tuple d}
    {j : Fin (levels d)} {v : SmallVec w d} {ω : (chosen d S.k).Draw d}

theorem center_run (h : Trial c m S N x z b j v ω)
    (ok : ValidStencil w S x z j (shiftedY (u := digits d S.k) v ω)) :
    ∃ t, Run c center m t (centerTime d (digits d S.k)) 1 ∧ Front m t 121 (b+3*d) ∧
      t.loc 121 ≠ 0 ∧ t.loc 122 = costFn w S x z j (shiftedY (u := digits d S.k) v ω) := by
  have h1 := Run.set c m 151 0 0 (by decide) rfl
  have hs := (Keep.set m 151 0 (by decide : 151 ≤ (151:Slot).val)).front (b+3*d)
  have g := h.frame hs (by decide) (by omega)
  obtain ⟨t,ht,hk,he⟩ := eval_run g.toEval (g.unbumped (Store.here ..)) ok.center
  have h2 := Run.set c t 122 (var 160) (t.loc 160) (by decide) rfl
  have h3 := Run.set c (t.set 122 (t.loc 160)) 121 1 1 (by decide) rfl
  have run := h1.seq (ht.seq (h2.seq h3))
  have hf := ((hs.trans hk (by decide) le_rfl).mono (by decide : 121 ≤ 151) le_rfl)
  refine ⟨_,run,(hf.save 122 _ (by decide)).save 121 _ (by decide),?_,?_⟩
  · rw [Store.here]; simp [Nat.ne_of_gt h.ready.pos]
  · rw [Store.other _ 121 122 _ (by decide),Store.here,he]

def Output (m : Store w) (b : ℕ) (o : Option (SmallVec w d)) :=
  match o with
  | none => m.loc 121 = 0
  | some g => m.loc 121 ≠ 0 ∧ HoldsArray m (b+2*d) g

theorem attempt_run (h : Trial c m S N x z b j v ω)
    (ok : ValidStencil w S x z j (shiftedY (u := digits d S.k) v ω)) :
    ∃ t, Run c attemptCode m t (tryTime d (digits d S.k)) (1+d*2) ∧ Front m t 120 (b+2*d) ∧
      Output t b (attempt (word w w) (digits d S.k) (costFn w S x z j) v ω) := by
  let u := digits d S.k
  let f := costFn w S x z j
  let y := shiftedY (u := u) v ω
  let I := fun i (t : Store w) => Front m t 120 (b+2*d) ∧ t.loc 122 = f y ∧
    (t.loc 121 ≠ 0 ↔ ∀ a : Fin d, a.val < i → passes f y a) ∧ Filled t (b+2*d) (slope f y) i
  obtain ⟨s,hs,hk,h1,h2⟩ := center_run h ok
  have init : I 0 (s.set 120 0) := by
    refine ⟨(hk.mono (by decide : 120 ≤ 121) (by omega : b+2*d ≤ b+3*d)).save 120 _ (by decide),
      (Store.other _ 120 122 _ (by decide)).trans h2,?_,fun _ hi => by omega⟩
    rw [Store.other _ 120 121 _ (by decide)]
    exact ⟨fun _ _ h => by omega, fun _ => h1⟩
  have step (i : Fin d) (t : Store w) (ht : I i.val t) (he : t.loc 120 = word w i.val) :
      ∃ a, Run c axis t a (axisTime d u) 2 ∧ a.loc 120 = word w i.val ∧
        I (i.val+1) (a.set 120 (word w (i.val+1))) := by
    have g := h.frame ht.1 (by decide) (by omega)
    obtain ⟨a,ha,hg,hc,hh,hf⟩ := axis_run g he ok ht.2.1 ht.2.2.2
    refine ⟨_,ha,(hg.loc _ (by decide)).trans he,(ht.1.trans hg (by decide) le_rfl).save 120 _ (by decide),
      (Store.other _ 120 122 _ (by decide)).trans (hc.trans ht.2.1),?_,hf⟩
    rw [Store.other _ 120 121 _ (by decide),hh,ht.2.2.1]
    constructor
    · rintro ⟨hp,hq⟩ a ha
      by_cases he : a = i
      · subst a; exact hq
      · exact hp a (by omega)
    · exact fun hp => ⟨fun a ha => hp a (by omega), hp i (by omega)⟩
  obtain ⟨t,ht,hg,_,hh,hf⟩ := Run.times c s d (axisTime d u) 2 120 (var 1) axis
    h.ready.dfit (by decide) I init (fun _ _ g => (g.1.loc 1 (by decide)).trans h.ready.dim) step
  refine ⟨_,hs.seq ht,hg,?_⟩
  have he : attempt (word w w) u f v ω =
      (if ∀ i, passes f y i then some (slope f y) else none) := rfl
  rw [he]
  split
  next hp => exact ⟨hh.mpr (fun i _ => hp i),fun i => hf i i.isLt⟩
  next hp =>
    change t.loc 121 = 0
    by_contra hv
    exact hp fun i => hh.mp hv i i.isLt

end NormANN.Asm
