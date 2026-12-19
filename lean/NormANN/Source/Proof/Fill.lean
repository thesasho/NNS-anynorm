import NormANN.Source.Proof.Difference
import NormANN.Source.Proof.Counted

namespace NormANN.Source.Distance
open WordRam RamLang Port Arithmetic Wide

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {c : Context d w} {p x y free : Nat} {m t : DataMemory w}
    {X Y : Coords d w} {a : Digits w}

private def state (p x y d w b i : Nat)
    (tmp : Option (Word w) × Option (Word w) × Option (Word w) × Option (Word w)) : Locals w :=
  [some (word w (p-d)),some (word w (p+14)),some (word w (p+24)),some (word w x),some (word w y),
   some (word w d),some (word w w),some (word w b),some (Wide.power (word w w) (word w b)),
   some (word w i),tmp.1,tmp.2.1,tmp.2.2.1,tmp.2.2.2]

private def loop := firstLoop (atStep 1 fillFn.body)

def fillWork (d b : Nat) := (4306+725*b)*d+20

theorem fill_run (lib : Library c.p) (h : Arena c p) (room : 61 ≤ free)
    (hx : PointAt p m x X) (hy : PointAt p m y Y) (ha : View c m (p+14) a) (bits : b+2 ≤ w) :
    ∃ t, Returns c free fillFn [word w (p-d),word w (p+14),word w (p+24),word w x,word w y,
      word w d,word w w,word w b,Wide.power (word w w) (word w b)] m (word w (p-d)) t
      (fillWork d b) 61 ∧
      (∀ i : Fin d, t (word w (p-d+i.val)) =
        words (word w w) b (difference (word w w) X Y) a i) ∧ Keeps m t (gridLive p d) := by
  let v := difference (word w w) X Y
  let vals := words (word w w) b v a
  let inv := fun (i : Nat) (s : DataMemory w) =>
    Keeps m s (gridLive p d) ∧ ∀ j : Fin d, j.val < i → s (word w (p-d+j.val)) = vals j
  have start : inv 0 m := ⟨Keeps.refl _,fun _ hj => by omega⟩
  have guard : ∀ i, i ≤ d → ∀ r, (loopTest loop).eval (state p x y d w b i r) =
      .ok (decide (i < d)) := fun _ hi _ => congrArg Except.ok (lt_guard h.dimFit hi)
  have steps := Run.counted (c := c) (free := free) (body := loopBody loop)
    d (4300+725*b) 61 0 (state p x y d w b) inv (none,none,none,none) start guard
  have := h.fit
  have := h.protect
  have fit : p ≤ modulus w := by omega
  have o := h.out 24 (by decide)
  have step (i : Fin d) (s : DataMemory w) tmp (hs : inv i.val s) :
      ∃ t r, Run c free (loopBody loop) (state p x y d w b i.val tmp) s
        (.next (state p x y d w b (i.val+1) r)) t (4300+725*b) 61 0 ∧ inv (i.val+1) t := by
    have sep : ∀ j, j < p-4*d → gridLive p d j := by unfold gridLive tempLive; omega
    obtain ⟨u,dr,dx,keep⟩ := diff_run (free := free-15) lib h (by omega)
      (hx.after hs.1 sep fit) (hy.after hs.1 sep fit) i
    let factor := Wide.power (word w w) (word w b)
    let z := save (p+24) (scale factor (v i)) u
    have scaled : View c z (p+24) (scale factor (v i)) := saved o
    have preserve : Keeps s z (tempLive p) := keep.save o (by unfold tempLive; omega)
    have frame := hs.1.trans (preserve.mono fun _ ht => ht.2)
    have den := frame.view ha (by unfold gridLive tempLive; omega)
    have div := div_run (free := free-12) lib.arith h.width (by omega) scaled den bits
    have wr : Writable c (word w (p-d+i.val)) := h.write (by omega) (by omega)
    refine ⟨update z (word w (p-d+i.val)) (vals i),
      (some (word w (p+24)),some (word w (p+24)),some (word w (p-d+i.val)),some (vals i)),?_,?_,?_⟩
    · apply Run.weaken
      · invoke_fn lib.diffFn from_lib lib with_frame 15 using dr
        invoke_fn lib.linear from_lib lib with_frame 16 using
          (scale_run factor h.width o dx (.inl rfl))
        run_math (word_add _ _)
        invoke_fn lib.divFn from_lib lib with_frame 12 using div
        run_write wr eqn rfl
        run_locals
        exact Run.pure (Eval.binary rfl rfl (word_add _ _) rfl)
      · change 2230+(429+(7+(26+(100+725*(b+2))+(5+6)))) ≤ _
        omega
      all_goals decide
    · exact frame.store (by omega) (by unfold gridLive; omega)
    · intro j hj
      by_cases eq : j = i
      · rw [eq,update_same]
      · have lt : j.val < i.val := by omega
        rw [update_other _ _ _ _ ((word_eq_iff_of_lt (by omega) (by omega)).not.mpr (by omega)),
          preserve _ (by omega) (by unfold tempLive; omega),hs.2 j lt]
  obtain ⟨t,r,run,frame,get⟩ := steps step
  refine ⟨t,?_,fun i => get i i.isLt,frame⟩
  apply Run.weaken
  · run_pure
    exact Run.seq run (Run.pure (.ret rfl))
  · change 3+(((4300+725*b+6)*d+6)+8) ≤ _
    unfold fillWork
    rw [show 4300+725*b+6 = 4306+725*b by omega]
    omega
  · decide
  · simp

end NormANN.Source.Distance
