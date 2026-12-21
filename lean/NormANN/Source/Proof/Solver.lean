import NormANN.Source.Proof.Attempt
import NormANN.Source.Algorithm.Solver

namespace NormANN.Source.Port
open WordRam RamLang

theorem Run.exit {c : Context d w} {free i j n : Nat} {l : Locals w}
    {m t : DataMemory w} {body : Stmt} {flow : Flow w} {test : Condition}
    (ok : test.eval l = .ok true) (run : Run c free body l m flow t i j n) (hs : flow.stops) :
    Run c free (.while test body) l m flow t (Compiler.conditionCost test+1+i) j n := by
  obtain ⟨_,_,_,ev,safe,time,peak,count⟩ := run
  exact ⟨_,_,_,.whileStop ok ev hs,safe,by omega,peak,count⟩

theorem Run.again {c : Context d w} {free i j n r h q : Nat} {l u : Locals w}
    {m t z : DataMemory w} {body rest : Stmt} {flow : Flow w} {test : Condition}
    (ok : test.eval l = .ok true) (first : Run c free body l m (.next u) t i j n)
    (tail : Run c free (.seq (.while test body) rest) u t flow z r h q) :
    Run c free (.seq (.while test body) rest) l m flow z
      (Compiler.conditionCost test+2+i+r) (max j h) (n+q) := by
  obtain ⟨_,_,_,ev,safe,time,peak,count⟩ := first
  obtain ⟨_,_,_,ev',safe',time',peak',count'⟩ := tail
  cases ev' with
  | sequence loop continuation =>
    refine ⟨_,_,_,.sequence (.whileContinue ok ev loop) continuation,?_,by omega,by omega,?_⟩
    · rw [List.append_assoc]
      exact (safe_append ..).mpr ⟨safe,safe'⟩
    · rw [List.append_assoc,requests_append,List.length_append,count,count']
  | sequenceStop loop stops =>
    exact ⟨_,_,_,.sequenceStop (.whileContinue ok ev loop) stops,
      (safe_append ..).mpr ⟨safe,safe'⟩,by omega,by omega,
      by rw [requests_append,List.length_append,count,count']⟩

theorem nonzero {i : Nat} (h : i+1 < modulus w) : (word w (i+1) != word w 0) = true :=
  bne_iff_ne.mpr ((word_eq_iff_of_lt h (by omega)).not.mpr (by omega))

theorem decrement {w : Nat} (hw : 5 < modulus w) (i : Nat) : word w (i+1) - word w 1 = word w i :=
  (word_sub _ _ (by omega) (by omega)).trans (by rw [Nat.add_sub_cancel])

macro "run_stop" : tactic => `(tactic| (apply Run.stop; swap; exact trivial))
macro "run_cost" : tactic =>
  `(tactic| (simp only [Compiler.primitive,Compiler.spill,Compiler.arguments,Compiler.atom,
    Compiler.epilogue,Compiler.conditionCost,List.length_append,List.length_nil,List.length_cons,
    Nat.reduceAdd,Nat.add_zero,Nat.zero_add] <;> (first | linarith only [] | omega)))

end NormANN.Source.Port

namespace NormANN.Source.Solver
open WordRam RamLang Port Arithmetic Wide Objective
open Distance (PointAt Coords Params)

set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

def retryFn := Algorithm.solver.functions[27]'(by decide)
def clampFn := Algorithm.solver.functions[28]'(by decide)
def clearFn := Algorithm.solver.functions[29]'(by decide)
def advanceFn := Algorithm.solver.functions[30]'(by decide)
def solveFn := Algorithm.solver.functions[31]'(by decide)
def markFn := Algorithm.solver.functions[32]'(by decide)
def marksFn := Algorithm.solver.functions[33]'(by decide)
def paintFn := Algorithm.solver.functions[34]'(by decide)

structure Library (p : Port.Program) : Prop extends objective : Objective.Library p where
  retryFn : p.table.functions[27]? = some Solver.retryFn
  clampFn : p.table.functions[28]? = some Solver.clampFn
  clearFn : p.table.functions[29]? = some Solver.clearFn
  advanceFn : p.table.functions[30]? = some Solver.advanceFn
  solveFn : p.table.functions[31]? = some Solver.solveFn
  markFn : p.table.functions[32]? = some Solver.markFn
  marksFn : p.table.functions[33]? = some Solver.marksFn
  paintFn : p.table.functions[34]? = some Solver.paintFn

structure Data (c : Context d w) (p x y u level : Nat) (m : DataMemory w)
    (X Y : Coords d w) (a : Digits w) (N : John d) (V : Tuple d × ℤ) : Prop
    extends Input c p x y u m X Y a where
  domain : Domain w u level N c.e.oracle V
  num : ∀ i, Rep u 34 (normalized u X Y i) (V.1 i)
  denom : Rep u 40 a V.2

variable {c : Context d w} {p x y free u level draw : Nat} {m t : DataMemory w}
    {X Y : Coords d w} {a : Digits w}
variable {v g acc : SmallVec w d} {z : Tuple d} {N : John d} {V : Tuple d × ℤ}

theorem Data.after (h : Data c p x y u level m X Y a N V) (keep : Keeps m t (fixed p d)) :
    Data c p x y u level t X Y a N V :=
  ⟨h.toInput.after keep,h.domain,h.num,h.denom⟩

def Draws (p : Nat) (m : DataMemory w) (b u : Nat) (ω : Fin n → (config u).Draw d) :=
  ∀ i, DrawAt p m (b+d*i.val) u (ω i)

def stride (d u : Nat) := 20*u*d
def rounds (u : Nat) := (2^u)^14

def Tape (p : Nat) (m : DataMemory w) (b u : Nat) (ω : Fin n → (config u).Block d) :=
  ∀ i, Draws p m (b+stride d u*i.val) u (ω i)

theorem Draws.after {ω : Fin n → (config u).Draw d} (h : Draws p m draw u ω)
    (keep : Keeps m t (fixed p d)) (fit : p ≤ modulus w) : Draws p t draw u ω :=
  fun i => (h i).after keep (by unfold fixed; omega) fit

theorem Tape.after {ω : Fin n → (config u).Block d} (h : Tape p m draw u ω)
    (keep : Keeps m t (fixed p d)) (fit : p ≤ modulus w) : Tape p t draw u ω :=
  fun i => (h i).after keep fit

theorem cap_power (h : Cap w u) (hp : e ≤ 32) :
    Wide.factor (word w w) u e = word w ((2^u)^e) ∧ (2^u)^e < modulus w := by
  have hm := Nat.mul_le_mul_right u hp
  have hb := h.bits
  rw [Wide.factor,Wide.power_eq (by omega : e*u ≤ w),← pow_mul,mul_comm e]
  exact ⟨rfl,Nat.pow_lt_pow_right (by decide) (by rw [mul_comm u]; omega)⟩

end NormANN.Source.Solver
