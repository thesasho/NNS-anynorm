import NormANN.Source.Proof.Difference
import NormANN.Source.Proof.Counted

namespace NormANN.Source.Distance
open WordRam RamLang Port Arithmetic Wide

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {c : Context d w} {p x y free : Nat} {m t : DataMemory w}
    {X Y : Coords d w} {a : Digits w}

private def partialMax (v : Point w d) (a : Digits w) (n : Nat) :=
  ((List.finRange d).take n).foldl
    (fun b j => maxWord (word w w) b (absWord (word w w) (v j))) a

private theorem more (v : Point w d) (i : Fin d) (a : Digits w) :
    partialMax v a (i.val+1) =
    maxWord (word w w) (partialMax v a i.val) (absWord (word w w) (v i)) := by
  have hi : i.val < (List.finRange d).length := by simp
  unfold partialMax
  rw [List.take_succ_eq_append_getElem hi,List.foldl_append,List.getElem_finRange]
  rfl

private def state (p x y d w i : Nat) (tmp : Option (Word w) × Option (Word w) × Option (Word w)) :
    Locals w :=
  [some (word w (p+14)),some (word w (p+24)),some (word w x),some (word w y),
    some (word w d),some (word w w),some (word w i),tmp.1,tmp.2.1,tmp.2.2]

private def loop := firstLoop (atStep 1 scanFn.body)

theorem scan_run (lib : Library c.p) (h : Arena c p) (room : 61 ≤ free)
    (hx : PointAt p m x X) (hy : PointAt p m y Y) (ha : View c m (p+14) a) :
    ∃ t, Returns c free scanFn [word w (p+14),word w (p+24),word w x,word w y,word w d,
      word w w] m (word w (p+14)) t (4706*d+20) 61 ∧
      View c t (p+14) (scan (word w w) (difference (word w w) X Y) a) ∧ Keeps m t (scanLive p) := by
  let v := difference (word w w) X Y
  let inv := fun i s => View c s (p+14) (partialMax v a i) ∧ Keeps m s (scanLive p)
  have start : inv 0 m := ⟨ha,Keeps.refl _⟩
  have guard : ∀ i, i ≤ d → ∀ r, (loopTest loop).eval (state p x y d w i r) =
      .ok (decide (i < d)) := fun _ hi _ => congrArg Except.ok (lt_guard h.dimFit hi)
  have steps := Run.counted (c := c) (free := free) (body := loopBody loop)
    d 4700 61 0 (state p x y d w) inv (none,none,none) start guard
  have fit : p ≤ modulus w := (Nat.le_add_right ..).trans h.fit
  have o := h.out 24 (by decide)
  have r := h.out 14 (by decide)
  have step (i : Fin d) (s : DataMemory w) tmp (hs : inv i.val s) :
      ∃ t b, Run c free (loopBody loop) (state p x y d w i.val tmp) s
        (.next (state p x y d w (i.val+1) b)) t 4700 61 0 ∧ inv (i.val+1) t := by
    have sep : ∀ j, j < p-4*d → scanLive p j := by unfold scanLive tempLive; omega
    obtain ⟨u,dr,dx,keep⟩ := diff_run (free := free-15) lib h (by omega)
      (hx.after hs.2 sep fit) (hy.after hs.2 sep fit) i
    have ar := abs_run (free := free-8) lib.arith h.width (by omega) o dx (.inl rfl)
    let magnitude := absWord (word w w) (v i)
    let z := save (p+24) magnitude u
    have old : View c z (p+14) (partialMax v a i.val) :=
      (keep.view hs.1 (by unfold tempLive; omega)).after o (by omega)
    have fresh : View c z (p+24) magnitude := saved o
    have mx := max_run (free := free-9) lib.arith h.width (by omega) r old fresh
      (.inl rfl) (.inr (.inl (by omega)))
    refine ⟨save (p+14) (maxWord (word w w) (partialMax v a i.val) magnitude) z,
      (some (word w (p+24)),some (word w (p+24)),some (word w (p+14))),?_,?_,?_⟩
    · apply Run.weaken
      · invoke_fn lib.diffFn from_lib lib with_frame 15 using dr
        invoke_fn lib.absFn from_lib lib with_frame 8 using ar
        invoke_fn lib.maxFn from_lib lib with_frame 9 using mx
        run_locals
        exact Run.pure (Eval.binary rfl rfl (word_add _ _) rfl)
      all_goals decide
    · rw [more]
      exact saved r
    · apply Keeps.save _ r (by unfold scanLive; omega)
      apply Keeps.save _ o (by unfold scanLive tempLive; omega)
      exact hs.2.trans (keep.mono fun _ ht => ht.2)
  obtain ⟨t,b,run,ht,frame⟩ := steps step
  refine ⟨t,?_,?_,frame⟩
  · apply Run.weaken
    · run_pure
      exact Run.seq run (Run.pure (.ret rfl))
    · change 3+(4706*d+6+8) ≤ _
      omega
    · decide
    · simp
  · simpa only [partialMax,List.take_of_length_le (show (List.finRange d).length ≤ d by simp)]
      using! ht

end NormANN.Source.Distance
