import NormANN.Source.Proof.BuildMemory
import NormANN.Source.Algorithm.Filter

namespace NormANN.Source.Build
open WordRam RamLang Port Arithmetic Distance
open Solver (Problem livePaint)
open Asm (Zone Segment ids ids_length span footprint capacity arena)
open scoped Classical

set_option maxHeartbeats 3000000
set_option maxRecDepth 26000

def classifyFn := Algorithm.filtering.functions[35]'(by decide)
def collectFn := Algorithm.filtering.functions[36]'(by decide)
def balancedFn := Algorithm.filtering.functions[37]'(by decide)
def chooseFn := Algorithm.filtering.functions[38]'(by decide)

structure Filters (p : Port.Program) : Prop extends solver : Solver.Library p where
  classify : p.table.functions[35]? = some classifyFn
  collect : p.table.functions[36]? = some collectFn
  balanced : p.table.functions[37]? = some balancedFn
  choose : p.table.functions[38]? = some chooseFn

theorem filters {p : Port.Program} (h : Includes p Algorithm.filtering) (id : p.id = 1) :
    Filters p := ⟨h.base.solver id,h.get 35,h.get 36,h.get 37,h.get 38⟩

def classifyWork (d k : Nat) := Solver.work d (digits d k)+100

variable {c : Context d w} {p a src dst free : Nat} {m t u : DataMemory w}
    {S : Setup d} {P : Fin n → Tuple d} {N : John d} {X : Group n}
    {hw : 10*digits d S.k ≤ w} {z : Fin n} {ω : S.Coins}

noncomputable def color (S : Setup d) (P : Fin n → Tuple d) (z : Fin n) (ω : S.Coins)
    (cut : Bool) (i : Fin n) :=
  if cut then S.paint (P z) ω (P i) else decide (S.remove (P z) (P i))

theorem classify_run (lib : Filters c.p) (h : Builder c p S N P m) (room : 204 ≤ free)
    (bound : a+stride d S.k ≤ retained n d S.k) (he : (S.sampleCodec hw).get m (a+3) = ω)
    (i z : Fin n) (cut : Bool) :
    ∃ t k, Returns c free classifyFn [word w p,word w i.val,word w z.val,word w a,flag w cut] m
      (flag w (color S P z ω cut i)) t (classifyWork d S.k) 204 k ∧ Keeps m t (livePaint p d) := by
  cases cut
  · obtain ⟨t,b,run,keep,ok⟩ := Solver.check_stored (free := free-12) lib.solver h.toProblem
      (by omega) h.params (h.row i) (h.row z) (h.legal i) (h.legal z) (by decide : 3 ≤ 5)
    have eq : b = color S P z ω false i := by
      apply Bool.eq_iff_iff.mpr
      simpa [color,Setup.remove] using! ok
    refine ⟨t,1,?_,keep⟩
    rw [←eq]
    apply Run.weaken
    · run_math (word_add _ _)
      run_read (h.arena.read (x := p+1) (by omega)) eqn h.params.dim
      run_math (word_mul _ _)
      run_math (word_mul _ _)
      run_math (word_mul _ _)
      apply Run.seq
      · apply Run.branchFalse
        · exact congrArg Except.ok (flag_true h.arena.width false)
        exact Run.pure .skip
      invoke_fn lib.checkFn from_lib lib with_frame 12 using run.release
      exact Run.pure (.ret rfl)
    · unfold classifyWork
      run_cost
    all_goals decide
  · obtain ⟨t,k,run,_,keep⟩ := Solver.paint_stored (free := free-34) lib.solver h.toProblem
      (by omega) h.params h.levels (h.row i) (h.row z) (h.legal i) (h.legal z) hw
      (by unfold stride at bound; have := h.keep; omega) he
    refine ⟨t,k,?_,keep⟩
    apply Run.weaken
    · run_math (word_add _ _)
      run_read (h.arena.read (x := p+1) (by omega)) eqn h.params.dim
      run_math (word_mul _ _)
      run_math (word_mul _ _)
      run_math (word_mul _ _)
      run_stop
      apply Run.branchTrue
      · exact congrArg Except.ok (flag_true h.arena.width true)
      run_math (word_add _ _)
      invoke_fn lib.paintFn from_lib lib with_frame 34 using run.release
      exact Run.pure (.ret rfl)
    · unfold classifyWork
      run_cost
    · decide
    · simp

end NormANN.Source.Build
