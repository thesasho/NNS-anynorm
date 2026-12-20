import NormANN.Source.Proof.BuildImage

namespace NormANN.Source.Port
open WordRam RamLang

theorem Run.charges {c : Context d w} {s : Stmt} {l : Locals w} {m t : DataMemory w}
    {flow : Flow w} (h : Run c free s l m flow t time peak k) : k ≤ time := by
  obtain ⟨xs,i,j,ev,safe,hi,hj,rfl⟩ := h
  apply le_trans _ hi
  clear hi hj safe
  induction ev with
  | primitive => simp [requests_ordinary]
  | norm => change 1 ≤ _; omega
  | skip | whileFalse | ret | callExhausts => simp [requests]
  | sequence | whileContinue => rw [requests_append,List.length_append]; omega
  | _ => omega

end NormANN.Source.Port
namespace NormANN.Source.Build
open WordRam RamLang Port Arithmetic Distance
open Solver (Problem livePaint)
open Asm (Zone Segment ids ids_length span footprint capacity arena)
open scoped Classical

set_option maxHeartbeats 3000000
set_option maxRecDepth 26000

def initWork (n : Nat) := 26*n+20

private def state (dst n i : Nat) (tmp : Option (Word w)) : Locals w :=
  [some (word w dst),some (word w n),some (word w i),tmp]
private def loop := firstLoop (atStep 1 initFn.body)

variable {c : Context d w} {p a src dst free : Nat} {m t u : DataMemory w}
    {S : Setup d} {P : Fin n → Tuple d} {N : John d} {X : Group n}
    {hw : 10*digits d S.k ≤ w} {z : Fin n} {ω : S.Coins}

theorem init_run (h : Builder c p S N P m) :
    let b := retained n d S.k
    ∃ t, Returns c free initFn [word w b,word w n] m 0 t (initWork n) 0 ∧
      Changes p d m t (span b n) ∧ Packed t b (ids (Finset.univ : Group n)) := by
  intro b
  have top : b+18*n ≤ p-4*d := h.top
  have := h.fit
  have fit : n < modulus w := by have := h.fitN; omega
  let inv := fun (i : Nat) (s : DataMemory w) =>
    Changes p d m s (span b n) ∧ ∀ j, j < i → s (word w (b+j)) = word w j
  have start : inv 0 m := ⟨Changes.refl _,fun _ hj => by omega⟩
  have guard : ∀ i, i ≤ n → ∀ r, (loopTest loop).eval (state b n i r) =
      .ok (decide (i < n)) := fun _ hi _ => congrArg Except.ok (lt_guard fit hi)
  have steps := Run.counted (c := c) (free := free) (body := loopBody loop)
    n 20 0 0 (state b n) inv none start guard
  have step (i : Fin n) (s : DataMemory w) tmp (hs : inv i.val s) :
      ∃ t r, Run c free (loopBody loop) (state b n i.val tmp) s
        (.next (state b n (i.val+1) r)) t 20 0 0 ∧ inv (i.val+1) t := by
    refine ⟨update s (word w (b+i.val)) (word w i.val),some (word w (b+i.val)),?_,
      hs.1.store (by omega) (by unfold span; omega),?_⟩
    · apply Run.weaken
      · run_math (word_add _ _)
        run_write (h.write (a := b+i.val) (by omega)) eqn rfl
        run_locals
        exact Run.pure (Eval.binary rfl rfl (word_add _ _) rfl)
      all_goals decide
    · intro j hj
      by_cases eq : j = i.val
      · subst j; exact update_same ..
      rw [update_other _ _ _ _ ((word_eq_iff_of_lt (by omega) (by omega)).not.mpr (by omega))]
      exact hs.2 _ (by omega)
  obtain ⟨t,r,run,f,out⟩ := steps step
  refine ⟨t,?_,f,?_⟩
  · apply Run.weaken
    · run_pure
      apply Run.seq
      · exact run
      exact Run.pure (.ret rfl)
    · unfold initWork; run_cost
    · decide
    · simp
  · rw [Asm.ids_univ]
    intro i hi
    rw [List.getElem_finRange]
    exact out i (by simpa using hi)

end NormANN.Source.Build
