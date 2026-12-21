import NormANN.Source.Proof.Collect
import NormANN.Push

namespace NormANN.Source.Build
open WordRam RamLang Port Arithmetic Distance
open Solver (Problem livePaint)
open Asm (Zone Segment ids ids_length span footprint capacity arena)
open scoped Classical

set_option maxHeartbeats 3000000
set_option maxRecDepth 26000

variable {c : Context d w} {p a src dst free : Nat} {m t u : DataMemory w}
    {S : Setup d} {P : Fin n → Tuple d} {N : John d} {X : Group n}
    {hw : 10*digits d S.k ≤ w} {z : Fin n} {ω : S.Coins}

theorem le_word {x y : Nat} (hx : x < modulus w) (hy : y < modulus w) :
    Comparison.test .le (word w x) (word w y) = decide (x ≤ y) := by
  simp only [Comparison.test,word_toNat_of_lt hx,word_toNat_of_lt hy]

theorem balanced_run {len x y : Nat} (fit : 4096*len < modulus w) (cap : x+y ≤ len) :
    Returns c free balancedFn [word w len,word w x,word w y] m
      (if 4096*x ≤ 4095*len ∧ 4096*y ≤ 4095*len then word w 3 else 0) m 60 0 := by
  have test (b : Nat) (hb : b ≤ len) := le_word (w := w) (x := 4096*b) (y := 4095*len)
    (by omega) (by omega)
  by_cases l : 4096*x ≤ 4095*len
  · have hl := (test x (by omega)).trans (decide_eq_true l)
    by_cases r : 4096*y ≤ 4095*len
    · rw [ite_eq_left ⟨l,r⟩]
      apply Run.weaken
      · run_math (word_mul _ _)
        run_math (word_mul _ _)
        run_stop
        apply Run.branchTrue
        · exact (congrArg Except.ok hl)
        run_math (word_mul _ _)
        apply Run.branchTrue
        · exact (congrArg Except.ok ((test y (by omega)).trans (decide_eq_true r)))
        exact Run.pure (.ret rfl)
      all_goals decide
    · rw [ite_eq_right (by tauto)]
      apply Run.weaken
      · run_math (word_mul _ _)
        run_math (word_mul _ _)
        apply Run.seq
        · apply Run.branchTrue
          · exact (congrArg Except.ok hl)
          run_math (word_mul _ _)
          apply Run.branchFalse
          · exact (congrArg Except.ok ((test y (by omega)).trans (decide_eq_false r)))
          exact Run.pure .skip
        exact Run.pure (.ret rfl)
      all_goals decide
  · rw [ite_eq_right (by tauto)]
    apply Run.weaken
    · run_math (word_mul _ _)
      run_math (word_mul _ _)
      apply Run.seq
      · apply Run.branchFalse
        · exact (congrArg Except.ok ((test x (by omega)).trans (decide_eq_false l)))
        exact Run.pure .skip
      exact Run.pure (.ret rfl)
    all_goals decide

structure Split (m : DataMemory w) (S : Setup d) (P : Fin n → Tuple d) (X : Group n)
    (a dst : Nat) (r : S.Rule n) : Prop where
  left : m (word w a) = word w (S.child P X r false).card
  right : m (word w (a+1)) = word w (S.child P X r true).card
  packedL : Packed m dst (ids (S.child P X r false))
  packedR : Packed m (dst+(S.child P X r false).card) (ids (S.child P X r true))
  seed : Asm.SeedIn (Codec.raw m) S a r

def counts (m : DataMemory w) (a x y : Nat) :=
  update (update m (word w a) (word w x)) (word w (a+1)) (word w y)

theorem Task.counts (h : Task c p S N P m X a src dst) {x y : Nat} :
    Changes p d m (Build.counts m a x y) (patch d S.k a dst X.card) := by
  have := h.zone.upper
  have := h.keep
  have := h.fit
  unfold stride at *
  apply Changes.store _ (by omega) (.inl (by unfold span stride; omega))
  exact (Changes.refl _).store (by omega) (.inl (by unfold span stride; omega))

theorem Task.split (h : Task c p S N P m X a src dst) {r : S.Rule n}
    (left : Packed m dst (ids (S.child P X r false)))
    (right : Packed m (dst+(S.child P X r false).card) (ids (S.child P X r true)))
    (seed : Asm.SeedIn (Codec.raw m) S a r) :
    Split (Build.counts m a (S.child P X r false).card (S.child P X r true).card) S P X a dst r := by
  have hi := h.zone.upper
  have := h.keep
  have := h.fit
  have := h.top
  have := h.zone.seg.end2
  have := h.zone.seg.low'
  have := Setup.children P X r
  unfold stride at hi
  have eq (x y i : Nat) (low : a+2 ≤ i) (bound : i < p-4*d) :
      Build.counts m a x y (word w i) = m (word w i) := by
    unfold Build.counts
    rw [update_other _ _ _ _ ((word_eq_iff_of_lt (by omega) (by omega)).not.mpr (by omega)),
      update_other _ _ _ _ ((word_eq_iff_of_lt (by omega) (by omega)).not.mpr (by omega))]
  refine ⟨?_,update_same ..,left.frame ?_,right.frame ?_,?_⟩
  · unfold Build.counts
    rw [update_other _ _ _ _ ((word_eq_iff_of_lt (by omega) (by omega)).not.mpr (by omega)),update_same]
  · intro i lo hi'
    rw [ids_length] at hi'
    exact eq _ _ i (by omega) (by omega)
  · intro i lo hi'
    rw [ids_length] at hi'
    exact eq _ _ i (by omega) (by omega)
  · cases r with
    | center => trivial
    | cut i coins =>
      obtain ⟨hw,e⟩ := seed
      refine ⟨hw,?_⟩
      exact (Codec.agrees (S.sampleCodec hw) (off := a+3) (fun j _ _ =>
        eq _ _ j (by omega) (by omega))).trans e

end NormANN.Source.Build
