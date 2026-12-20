import NormANN.Source.Proof.Choose
import NormANN.Source.Algorithm.Sample
import NormANN.Source.Proof.Sizing

namespace NormANN.Source.Port
open WordRam RamLang

theorem Run.random {c : Context d w} {addr : Atom} {l u : Locals w} {x : Word w} {m : DataMemory w}
    (ha : addr.eval l = .ok x) (hx : x.toNat < c.l.random)
    (hu : writeLocal l dst (c.e.ρ x) = .ok u) :
    Run c free (.primitive (.random dst addr)) l m (.next u) m
      (Compiler.primitive (.random dst addr)).length 0 := by
  refine ⟨[.access (.randomRead x (c.e.ρ x))],_,_,.primitive (event := some (.randomRead x (c.e.ρ x)))
    ?_,?_,le_rfl,le_rfl,rfl⟩
  · simp [Primitive.eval,ha,bind,Except.bind,hu,Pure.pure,Except.pure]
  · simp [Safe,accesses,Compiler.Separated,ABI.applicationEvent,Permitted,hx]

macro "run_random" allowed:term : tactic =>
  `(tactic| (run_locals; apply Run.seq; exact Run.random rfl $allowed rfl))

end NormANN.Source.Port

namespace NormANN.Source.Build
open WordRam RamLang Port Arithmetic Distance
open Solver (Problem livePaint)
open Asm (Zone Segment ids ids_length span footprint capacity arena)
open scoped Classical

set_option maxHeartbeats 3000000
set_option maxRecDepth 26000

def copyFn := Algorithm.sampling.functions[39]'(by decide)
def drawFn := Algorithm.sampling.functions[40]'(by decide)
def sampleFn := Algorithm.sampling.functions[41]'(by decide)

structure Sampling (p : Port.Program) : Prop extends filter : Filters p where
  copy : p.table.functions[39]? = some copyFn
  draw : p.table.functions[40]? = some drawFn
  sampleFn : p.table.functions[41]? = some Build.sampleFn

theorem sampling {p : Port.Program} (h : Includes p Algorithm.sampling) (id : p.id = 1) :
    Sampling p := ⟨filters h.base id,h.get 39,h.get 40,h.get 41⟩

private def state (x y len i : Nat)
    (tmp : Option (Word w) × Option (Word w) × Option (Word w)) : Locals w :=
  [some (word w x),some (word w y),some (word w len),some (word w i),tmp.1,tmp.2.1,tmp.2.2]
private def loop := firstLoop (atStep 1 copyFn.body)
def copyWork (len : Nat) := 46*len+20

variable {c : Context d w} {p a src dst free : Nat} {m t u : DataMemory w}
    {S : Setup d} {P : Fin n → Tuple d} {N : John d} {X : Group n}
    {hw : 10*digits d S.k ≤ w} {z : Fin n} {ω : S.Coins}

theorem copy_run (h : Builder c p S N P m) {x y len : Nat}
    (dstFit : x+len ≤ p-4*d) (srcFit : y+len ≤ c.l.random) :
    ∃ t, Returns c free copyFn [word w x,word w y,word w len] m 0 t (copyWork len) 0 ∧
      Changes p d m t (span x len) ∧
      ∀ i, i < len → t (word w (x+i)) = c.e.ρ (word w (y+i)) := by
  have := h.fit
  have fit : len < modulus w := by have := h.fitR; omega
  let inv := fun (i : Nat) (s : DataMemory w) =>
    Changes p d m s (span x len) ∧ ∀ j, j < i → s (word w (x+j)) = c.e.ρ (word w (y+j))
  have start : inv 0 m := ⟨Changes.refl _,fun _ hj => by omega⟩
  have guard : ∀ i, i ≤ len → ∀ r, (loopTest loop).eval (state x y len i r) =
      .ok (decide (i < len)) := fun _ hi _ => congrArg Except.ok (lt_guard fit hi)
  have steps := Run.counted (c := c) (free := free) (body := loopBody loop)
    len 40 0 0 (state x y len) inv (none,none,none) start guard
  have step (i : Fin len) (s : DataMemory w) tmp (hs : inv i.val s) :
      ∃ t r, Run c free (loopBody loop) (state x y len i.val tmp) s
        (.next (state x y len (i.val+1) r)) t 40 0 0 ∧ inv (i.val+1) t := by
    let v := c.e.ρ (word w (y+i.val))
    have rand : (word w (y+i.val)).toNat < c.l.random := (Nat.mod_le _ _).trans_lt (by omega)
    have wr := h.write (a := x+i.val) (by omega)
    refine ⟨update s (word w (x+i.val)) v,
      (some (word w (x+i.val)),some v,some (word w (y+i.val))),?_,
      hs.1.store (by omega) (by unfold span; omega),?_⟩
    · apply Run.weaken
      · run_math (word_add _ _)
        run_math (word_add _ _)
        run_random rand
        run_write wr eqn rfl
        run_locals
        exact Run.pure (Eval.binary rfl rfl (word_add _ _) rfl)
      all_goals decide
    · intro j hj
      by_cases eq : j = i.val
      · subst j; exact update_same ..
      rw [update_other _ _ _ _ ((word_eq_iff_of_lt (by omega) (by omega)).not.mpr (by omega))]
      exact hs.2 _ (by omega)
  obtain ⟨t,b,run,f,output⟩ := steps step
  refine ⟨t,?_,f,output⟩
  apply Run.weaken
  · run_pure
    apply Run.seq
    · exact run
    exact Run.pure (.ret rfl)
  · unfold copyWork; run_cost
  · decide
  · simp

end NormANN.Source.Build
