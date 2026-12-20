import NormANN.Source.Proof.SampleNode
import NormANN.Source.Algorithm.Tree
import NormANN.Push

namespace NormANN.Source.Build
open WordRam RamLang Port Arithmetic Distance
open Solver (Problem livePaint)
open Asm (Zone Segment ids ids_length span footprint capacity arena)
open scoped Classical

set_option maxHeartbeats 3000000
set_option maxRecDepth 26000

def enqueueFn := Algorithm.tree.functions[42]'(by decide)
def quotaFn := Algorithm.tree.functions[43]'(by decide)
def forkFn := Algorithm.tree.functions[44]'(by decide)
def processFn := Algorithm.tree.functions[45]'(by decide)
def growFn := Algorithm.tree.functions[46]'(by decide)

structure Trees (p : Port.Program) : Prop extends sampling : Sampling p where
  enqueue : p.table.functions[42]? = some enqueueFn
  quota : p.table.functions[43]? = some quotaFn
  fork : p.table.functions[44]? = some forkFn
  process : p.table.functions[45]? = some processFn
  grow : p.table.functions[46]? = some growFn

theorem trees {p : Port.Program} (h : Includes p Algorithm.tree) (id : p.id = 1) :
    Trees p := ⟨sampling h.base id,h.get 42,h.get 43,h.get 44,h.get 45,h.get 46⟩

variable {c : Context d w} {p a src dst free : Nat} {m t u : DataMemory w}
    {S : Setup d} {P : Fin n → Tuple d} {N : John d} {X : Group n}
    {hw : 10*digits d S.k ≤ w} {z : Fin n} {ω : S.Coins}

def put (m : DataMemory w) (a : Nat) : List Nat → DataMemory w
  | [] => m
  | x::xs => put (update m (word w a) (word w x)) (a+1) xs

theorem put_frame (xs : List Nat) (fit : a+xs.length ≤ modulus w) :
    Changes p d m (put m a xs) (span a xs.length) := by
  induction xs generalizing m a with
  | nil => exact Changes.refl _
  | cons x xs ih =>
    rw [List.length_cons] at fit ⊢
    unfold put
    exact ((Changes.refl m).store (a := a) (by omega) (by unfold span; omega)).trans
      ((ih (a := a+1) (by omega)).mono (by unfold span; omega))

theorem put_read (xs : List Nat) (fit : a+xs.length ≤ modulus w) (i : Nat) (hi : i < xs.length) :
    put m a xs (word w (a+i)) = word w xs[i] := by
  induction xs generalizing m a i with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.length_cons] at fit
    cases i with
    | zero =>
      have f := put_frame (m := update m (word w a) (word w x)) (p := modulus w) (d := 0)
        (a := a+1) xs (by omega)
      exact (f.atLow le_rfl (i := a) (by omega) (by unfold span; omega)).trans (update_same ..)
    | succ i =>
      rw [put,show a+i.succ = a+1+i by omega]
      exact ih (by omega) i (by simpa using hi)

def queued (m : DataMemory w) (a src dst len j next : Nat) :=
  put m a [src,dst,len,j,next]

theorem job_at (fit : a+5 ≤ modulus w) :
    Asm.Job (bank (queued m a src dst len j next)) a src dst len j next := by
  have get := put_read (m := m) (a := a) [src,dst,len,j,next] fit
  exact ⟨get 0 (by simp),get 1 (by simp),get 2 (by simp),get 3 (by simp),get 4 (by simp)⟩

theorem enqueue_run (h : Builder c p S N P m) (fit : a+5 ≤ p) :
    Returns c free enqueueFn [word w a,word w src,word w dst,word w len,word w j,word w next] u
      (word w a) (queued u a src dst len j next) 70 0 := by
  apply Run.weaken
  · run_write (h.write (a := a) (by omega)) eqn rfl
    run_math (word_add _ _)
    run_write (h.write (a := a+1) (by omega)) eqn rfl
    run_math (word_add _ _)
    run_write (h.write (a := a+2) (by omega)) eqn rfl
    run_math (word_add _ _)
    run_write (h.write (a := a+3) (by omega)) eqn rfl
    run_math (word_add _ _)
    run_write (h.write (a := a+4) (by omega)) eqn rfl
    exact Run.pure (.ret rfl)
  all_goals decide

theorem quota_run (hw : 5 < modulus w) (fit : len < modulus w) :
    Returns c free quotaFn [word w len] m (word w (Asm.quota len)) m 40 0 := by
  cases len with
  | zero =>
    apply Run.weaken
    · run_stop
      apply Run.branchTrue
      · change Except.ok ((0 : Word w) == 0) = _; simp
      exact Run.pure (.ret rfl)
    all_goals decide
  | succ len =>
    apply Run.weaken
    · apply Run.seq
      · apply Run.branchFalse
        · exact congrArg Except.ok (Bool.eq_false_iff.mpr (mt beq_iff_eq.mp (bne_iff_ne.mp (nonzero fit))))
        exact Run.pure .skip
      run_math (word_mul _ _)
      run_math (word_sub _ _ (by omega) (by omega))
      exact Run.pure (.ret rfl)
    all_goals decide

end NormANN.Source.Build
