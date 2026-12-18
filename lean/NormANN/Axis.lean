import NormANN.Stencil
namespace NormANN.Asm
open WordRam Exp Wide
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def neighbor (a : Exp) :=
  (assign 150 (var 120)).seq ((assign 151 a).seq evaluateAt)
def both := (neighbor 16).seq ((assign 123 (var 160)).seq (neighbor (-16)))
def gapExp := nonneg (var 4) (12 - ((var 123-var 122) - (var 122-var 160))) (var 121) 0
def axis := both.seq ((assign 121 gapExp).seq (write (var 73+var 120) (var 123-var 122)))

def neighborTime (d u : ℕ) := 1+(1+evalTime d u)
def axisTime (d u : ℕ) := (neighborTime d u+(1+neighborTime d u))+(1+1)
def plus (f : SmallVec w d → Word w) (y : SmallVec w d) (i : Fin d) := f (bump y i (word w 16))
def minus (f : SmallVec w d → Word w) (y : SmallVec w d) (i : Fin d) := f (bump y i (-word w 16))
def passes (f : SmallVec w d → Word w) (y : SmallVec w d) (i : Fin d) :=
  gap (word w w) (f y) (plus f y i) (minus f y i)
def slope (f : SmallVec w d → Word w) (y : SmallVec w d) (i : Fin d) := plus f y i - f y

variable {m : Store w} {c : Context d w} {S : Setup d} {N : John d} {x z : Tuple d}
    {j : Fin (levels d)} {v : SmallVec w d} {ω : (chosen d S.k).Draw d}

abbrev shiftedY (v : SmallVec w d) (ω : (config u).Draw d) := perturbWords (word w w) u v ω

theorem neighbor_run (h : Trial c m S N x z b j v ω)
    {i : Fin d} (hi : m.loc 120 = word w i.val) (a : Exp) (ha : a.Small)
    (he : a.eval (m.set 150 (word w i.val)) = r)
    (ok : ValidPoint w S x z j (bump (shiftedY (u := digits d S.k) v ω) i r)) :
    ∃ t, Run c (neighbor a) m t (neighborTime d (digits d S.k)) 1 ∧ Front m t 150 (b+3*d) ∧
      t.loc 160 = costFn w S x z j (bump (shiftedY (u := digits d S.k) v ω) i r) := by
  let s := m.set 150 (word w i.val)
  let t := s.set 151 r
  have hg : Front m t 150 (b+3*d) :=
    ((Keep.set m 150 _ (by decide : 150 ≤ (150:Slot).val)).save 151 _ (by decide)).front _
  have h' := h.frame hg (by decide) (by omega)
  have hv := h'.bumped i (by unfold t s; rw [Store.other _ 151 150 _ (by decide),Store.here])
    (show t.loc 151 = r from Store.here ..)
  obtain ⟨l,hl,hk,hr⟩ := eval_run h'.toEval hv ok
  have h1 := Run.set c m 150 (var 120) _ (by decide) hi
  have h2 := Run.set c s 151 a r ha he
  have run := h1.seq (h2.seq hl)
  exact ⟨_,run,hg.trans hk (by decide) le_rfl,hr⟩

theorem both_run (h : Trial c m S N x z b j v ω)
    {i : Fin d} (hi : m.loc 120 = word w i.val)
    (ok : ValidStencil w S x z j (shiftedY (u := digits d S.k) v ω)) :
    let y := shiftedY (u := digits d S.k) v ω
    let f := costFn w S x z j
    let k := neighborTime d (digits d S.k)
    ∃ t, Run c both m t (k+(1+k)) 2 ∧ Front m t 123 (b+3*d) ∧
      t.loc 123 = plus f y i ∧ t.loc 160 = minus f y i := by
  obtain ⟨t,ht,hk,he⟩ := neighbor_run h hi 16 (by decide) rfl (ok.plus i)
  have hs := Run.assign c t 123 (var 160) (by decide)
  let s := t.set 123 (t.loc 160)
  have hg : Front m s 123 (b+3*d) := (hk.mono (by decide : 123 ≤ 150) le_rfl).save 123 _ (by decide)
  have g := h.frame hg (by decide) (by omega)
  obtain ⟨l,hl,hv,hm⟩ := neighbor_run g ((hg.loc _ (by decide)).trans hi) (-16) (by decide)
    (by rw [neg_eval,nat_eval]) (ok.minus i)
  have run := ht.seq (hs.seq hl)
  exact ⟨_,run,hg.trans hv (by decide) le_rfl,
    (hv.loc _ (by decide)).trans ((Store.here ..).trans he),hm⟩

theorem axis_run (h : Trial c m S N x z b j v ω) {i : Fin d} (hi : m.loc 120 = word w i.val)
    (ok : ValidStencil w S x z j (shiftedY (u := digits d S.k) v ω))
    (hc : m.loc 122 = costFn w S x z j (shiftedY (u := digits d S.k) v ω))
    (hf : Filled m (b+2*d) (slope (costFn w S x z j) (shiftedY (u := digits d S.k) v ω)) i.val) :
    let y := shiftedY (u := digits d S.k) v ω
    let f := costFn w S x z j
    ∃ t, Run c axis m t (axisTime d (digits d S.k)) 2 ∧ Front m t 121 (b+2*d) ∧
      t.loc 122 = m.loc 122 ∧ (t.loc 121 ≠ 0 ↔ m.loc 121 ≠ 0 ∧ passes f y i) ∧
      Filled t (b+2*d) (slope f y) (i.val+1) := by
  let y := shiftedY (u := digits d S.k) v ω
  let f := costFn w S x z j
  obtain ⟨t,ht,hk,hp,hm⟩ := both_run h hi ok
  let g := if passes f y i then m.loc 121 else 0
  have he : gapExp.eval t = g := by
    rw [gapExp,nonneg_eval,var_eval,hk.loc _ (by decide),h.ready.width,sub_eval,sub_eval,
      sub_eval,sub_eval,var_eval,hp,var_eval,hk.loc _ (by decide),hc,var_eval,hm,var_eval,hk.loc _ (by decide)]
    rfl
  let s := t.set 121 g
  have hg : Front m s 121 (b+3*d) := (hk.mono (by decide : 121 ≤ 123) le_rfl).save 121 g (by decide)
  have hs := Run.set c t 121 gapExp g (by decide) he
  have hwr := Run.write c s (var 73 + var 120) (var 123 - var 122) (by decide) (by decide)
    (i := b+2*d+i.val) (by
      rw [add_eval,var_eval,hg.loc _ (by decide),h.scratch,var_eval,hg.loc _ (by decide),hi,word_add])
    (by have := h.lo; omega) (by have := h.ready.hi; omega)
  have hh : s.loc 122 = m.loc 122 :=
    (Store.other t 121 122 _ (by decide)).trans (hk.loc _ (by decide))
  have hv : (var 123-var 122).eval s = slope f y i := by
    rw [sub_eval,var_eval,var_eval,hh,hc,show s.loc 123 = _ from Store.other t 121 123 g (by decide),hp]
    rfl
  rw [hv] at hwr
  have hfill : Filled s (b+2*d) (slope f y) i.val := by
    intro a ha; rw [hg.data _ (by omega)]; exact hf a ha
  have run := ht.seq (hs.seq hwr)
  refine ⟨_,run,(hg.mono le_rfl (by omega : b+2*d ≤ b+3*d)).put _ _ (by omega),hh,?_,hfill.next⟩
  change s.loc 121 ≠ 0 ↔ _
  rw [show s.loc 121 = g from Store.here ..]
  change g ≠ 0 ↔ m.loc 121 ≠ 0 ∧ passes f y i
  unfold g; split <;> simp_all only [Bool.false_eq_true,ne_eq,and_true,and_false,not_true_eq_false]

end NormANN.Asm
