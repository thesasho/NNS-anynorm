import NormANN.Source.Proof.Split

namespace NormANN.Source.Build
open WordRam RamLang Port Arithmetic Distance
open Solver (Problem livePaint)
open Asm (Zone Segment ids ids_length span footprint capacity arena)
open scoped Classical

set_option maxHeartbeats 3000000
set_option maxRecDepth 26000

def chooseWork (d k len : Nat) := 3*passWork d k len+300

def tag {S : Setup d} (w : Nat) (res : Option (S.Rule n)) := word w (res.elim 0 Asm.ruleTag)

variable {c : Context d w} {p a src dst free : Nat} {m t u : DataMemory w}
    {S : Setup d} {P : Fin n → Tuple d} {N : John d} {X : Group n}
    {hw : 10*digits d S.k ≤ w} {z : Fin n} {ω : S.Coins}

theorem choose_run (lib : Filters c.p) (h : Task c p S N P m X a src dst) (room : 233 ≤ free)
    (hx : X.Nonempty) (he : (S.sampleCodec hw).get m (a+3) = ω) (z : Fin n) :
    ∃ t k, Returns c free chooseFn
      [word w p,word w src,word w X.card,word w dst,word w z.val,word w a] m
      (tag w (S.test P X z ω)) t (chooseWork d S.k X.card) 233 k ∧
      Changes p d m t (patch d S.k a dst X.card) ∧
      ∀ r, S.test P X z ω = some r → Split t S P X a dst r ∧ Asm.ruleId r = z := by
  let Y := Asm.survivors S P X z
  have eq : X.filter (fun i => Asm.judgePred S P z ω false false i) = Y := by
    unfold Y
    rw [← Asm.center_filter]; ext; simp [Asm.judgePred]
  have le : Y.card ≤ X.card := Finset.card_le_card (Setup.child_subset ..)
  have cap : 0+Y.card ≤ X.card := by omega
  obtain ⟨s,k,first,f,out⟩ := pass_run (free := free-14) lib h (by omega) he false false 0 eq cap
  obtain ⟨hs,es,g⟩ := h.preserve he f cap
  have fit : 4096*X.card < modulus w :=
    (Nat.mul_le_mul_left _ (show X.card ≤ n by simpa using! Finset.card_le_univ X)).trans_lt h.fitN
  have test := le_word (w := w) (x := 2*Y.card) (y := X.card) (by omega) (by omega)
  have := h.zone.upper
  have := h.keep
  have wr := h.write (a := a) (by unfold stride at *; omega)
  have wr' := h.write (a := a+1) (by unfold stride at *; omega)
  rw [Setup.test,Asm.heavy_iff hx]
  by_cases heavy : 2*Y.card ≤ X.card
  · rw [ite_eq_left heavy]
    have er := Asm.center_empty S P X z
    have right : Packed s (dst+Y.card) (ids (S.child P X (.center z) true)) := by
      rw [er]; simp [Packed,Asm.Packed,Asm.ids]
    have split := hs.split (r := .center z) out right trivial
    rw [er,Finset.card_empty] at split
    refine ⟨counts s a Y.card 0,k,?_,g.trans hs.counts,?_⟩
    · apply Run.weaken
      · invoke_fn lib.collect from_lib lib with_frame 14 using first
        run_math (word_mul _ _)
        run_stop
        apply Run.branchTrue
        · exact congrArg Except.ok (test.trans (decide_eq_true heavy))
        run_write wr eqn rfl
        run_math (word_add _ _)
        run_write wr' eqn rfl
        exact Run.pure (.ret rfl)
      · unfold chooseWork; run_cost
      · decide
      · simp
    · rintro r eq'
      cases eq'
      exact ⟨split,rfl⟩
  rw [ite_eq_right heavy]
  let L := S.child P X (.cut z ω) false
  let R := S.child P X (.cut z ω) true
  have bound : L.card+R.card ≤ X.card := Setup.children ..
  have lc : 0+L.card ≤ X.card := by omega
  obtain ⟨u,j,left,fl,ol⟩ := pass_run (free := free-14) lib hs (by omega) es true false 0
    (Asm.cut_filter S P X z ω false) lc
  obtain ⟨hu,eu,gl⟩ := hs.preserve es fl lc
  obtain ⟨t,i,right,fr,orr⟩ := pass_run (free := free-14) lib hu (by omega) eu true true L.card
    (Asm.cut_filter S P X z ω true) bound
  obtain ⟨ht,et,gr⟩ := hu.preserve eu fr bound
  have packed : Packed t dst (ids L) := by
    apply ol.frame
    intro b lo hi
    rw [ids_length] at hi
    change b < dst+L.card at hi
    have := h.zone.seg.end2
    have := h.top
    exact fr.atLow h.fit (i := b) (by omega) (by unfold span; omega)
  let mem := counts t a L.card R.card
  have balance := balanced_run (c := c) (m := mem) (free := free-8) fit bound
  rw [Asm.balanced_iff hx]
  refine ⟨mem,k+j+i,?_,((g.trans gl).trans gr).trans ht.counts,?_⟩
  · have value (q : Prop) [Decidable q] : tag (S := S) w (if q then some (.cut z ω) else none) =
        (if q then word w 3 else 0) := by split <;> rfl
    rw [value]
    have cmp : Returns c (free-8) balancedFn [word w X.card,word w L.card,word w R.card] mem
        (if 4096*L.card ≤ 4095*X.card ∧ 4096*R.card ≤ 4095*X.card then word w 3 else 0) mem 60 0 := balance
    apply Run.weaken
    · invoke_fn lib.collect from_lib lib with_frame 14 using first
      run_math (word_mul _ _)
      apply Run.seq
      · apply Run.branchFalse
        · exact congrArg Except.ok (test.trans (decide_eq_false heavy))
        exact Run.pure .skip
      invoke_fn lib.collect from_lib lib with_frame 14 using left
      run_math (word_add _ _)
      invoke_fn lib.collect from_lib lib with_frame 14 using right
      run_write wr eqn rfl
      run_math (word_add _ _)
      run_write wr' eqn rfl
      invoke_fn lib.balanced from_lib lib with_frame 8 using cmp
      run_locals
      apply Run.pure
      apply Eval.ret
      change Except.ok (if 4096*L.card ≤ 4095*X.card ∧ 4096*R.card ≤ 4095*X.card then word w 3 else 0) = _
      congr 2
    · unfold chooseWork; run_cost
    · decide
    · omega
  · intro r ok
    split at ok
    · cases ok
      exact ⟨ht.split packed orr ⟨hw,et⟩,rfl⟩
    · contradiction

end NormANN.Source.Build
