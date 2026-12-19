import NormANN.Source.Programs
import NormANN.Source.Compiler.PortSteps

namespace NormANN.Source.Tests.Oracle
open WordRam RamLang Port

def routines : Bundle := ram_module Probe after Algorithm.oracle {
  fn probe(ptr, x, y, saved) {
    store(ptr, x);
    let first = norm(ptr);
    store(ptr, y);
    let second = norm(ptr);
    return combine(saved, first, second);
  }

  fn combine(saved, first, second) {
    return saved + first + second;
  }
}

def program := Port.link routines "probe"

def probe := program.table.functions[2]'(by decide)
def combine := program.table.functions[3]'(by decide)

theorem peak : Stack.analyze program.table = .ok #[14,3,16,7] := by rfl

-- A caller of the external signature cannot accidentally use plain compilation.
example : Compiler.compile program.table = .error (.source (.missingReturn "norm")) := by rfl

/-- error: duplicate function 'norm' -/
#guard_msgs in
#check ram_extern Duplicate after sharedSource { fn norm(buffer); }

/-- error: function 'norm' expects 1 arguments, got 2 -/
#guard_msgs in
#check ram_module Bad after sharedSource { fn probe(ptr) { return norm(ptr, ptr); } }

theorem combine_contract (e : Port.Env d w) (free : Nat) (m : DataMemory w)
    (saved x y : Word w) :
    Port.Contract program e free combine.body
      [some saved,some x,some y,none,none] m
      (fun flow out log => flow = .returned (saved+x+y) ∧ out = m ∧ log = []) 22 0 := by
  let h : Evaluation program.table e.ρ free combine.body
      [some saved,some x,some y,none,none] m (.returned (saved+x+y)) m [] :=
    .sequence (.primitive (event := none) rfl)
      (.sequence (.primitive (event := none) rfl) (.ret rfl))
  exact Contract.ofEval (Eval.ofPlain h) ⟨rfl,rfl,rfl⟩ (Nat.le_refl 22) (Nat.le_refl 0)

def events (e : Port.Env d w) (m : DataMemory w) (ptr x y : Word w) : Log d w :=
  let first := update m ptr x
  let second := update first ptr y
  [.access (.dataWrite ptr x), .norm (request e first ptr),
   .access (.dataWrite ptr y), .norm (request e second ptr)]

/-- Two writes and two requests in program order. The second request and the
    ordinary helper must both preserve the first reply and the live parameter. -/
theorem contract (e : Port.Env 1 w) (m : DataMemory w) (ptr x y saved : Word w)
    {free : Nat} (room : 7 ≤ free)
    (hx : Valid e (update m ptr x) ptr) (hy : Valid e (update (update m ptr x) ptr y) ptr) :
    let first := update m ptr x
    let second := update first ptr y
    Port.Contract program e free probe.body
      [some ptr,some x,some y,some saved,none,none,none] m
      (fun flow out log =>
        flow = .returned (saved + reply e first ptr + reply e second ptr) ∧
        out = second ∧ log = events e m ptr x y) 114 7 := by
  intro first second
  have room' : normDecl.frameSize ≤ free := by change 3 ≤ free; omega
  have room'' : combine.frameSize ≤ free := room
  refine Contract.afterPrimitive (work := 109) (event := some (.dataWrite ptr x)) rfl ?_
  refine Contract.afterNorm (work := 83) (peak := 7) rfl room' hx rfl ?_
  refine Contract.afterPrimitive (work := 78) (event := some (.dataWrite ptr y)) rfl ?_
  refine Contract.afterNorm (work := 52) (peak := 7) rfl room' hy rfl ?_
  let answer₁ := reply e first ptr
  let answer₂ := reply e second ptr
  have hc := combine_contract e (free - combine.frameSize) second saved answer₁ answer₂
  port_call 3 combine with [saved,answer₁,answer₂] using hc then_budget 8 0
  rintro flow out log ⟨rfl,rfl,rfl⟩
  refine ⟨_,_,rfl,rfl,?_⟩
  exact Contract.ofEval (.ret rfl) ⟨rfl,rfl,rfl⟩ le_rfl (Nat.zero_le _)

/-- This one-dimensional oracle is within one of absolute value. It returns
    a negative signed reply at zero. The stack has exactly 16 words. -/
def demo : Port.Env 1 16 where
  oracle := fun z => |z 0| - 1
  ρ := zeroMemory 16
  bits := 8
  words := 1016
  stack := ⟨1000,16⟩
  fit := by decide

def ptr : Word 16 := 10
def negNine := BitVec.ofInt 16 (-9)

theorem one (m : DataMemory 16) (x : Word 16) :
    args 1 (update m ptr x) ptr = fun _ => x.toInt := by
  funext i
  simp [args,word]

theorem valid (m : DataMemory 16) (x : Word 16) (h : x = 0 ∨ x = negNine) :
    Valid demo (update m ptr x) ptr := by
  refine ⟨by decide,?_,?_,?_⟩
  · intro i
    have hi : i.val = 0 := by omega
    rw [hi]
    unfold Region.Contains
    decide
  · rw [one]
    intro i
    change |x.toInt| ≤ (2:ℤ) ^ demo.bits
    rcases h with rfl | rfl <;> decide
  · unfold reply
    rw [one]
    rcases h with rfl | rfl <;> decide

theorem example_contract (m : DataMemory 16) :
    Port.Contract program demo 7 probe.body
      [some ptr,some 0,some negNine,some 11,none,none,none] m
      (fun flow out log =>
        flow = .returned 18 ∧ out = update m ptr negNine ∧
        (requests log).map (·.answer) = [-1,8] ∧
        (requests log).map (fun r => r.argument 0) = [0,-9] ∧
        Safe demo 0 ⟨1016,0,134,2⟩ log) 114 7 := by
  have h := contract demo m ptr 0 negNine 11 (free := 7) le_rfl
    (valid m _ (.inl rfl)) (valid _ _ (.inr rfl))
  refine h.consequence ?_ le_rfl le_rfl
  rintro flow out log ⟨rfl,rfl,rfl⟩
  refine ⟨?_,update_shadow ..,?_,?_,?_⟩
  · unfold reply
    rw [one,one]
    decide
  · simp only [events,request,one]
    decide
  · simp only [events,request,one]
    decide
  · simp [Safe,events,accesses,Compiler.Separated,Permitted]
    decide

example (m : DataMemory 16) : ¬ Valid demo m 1000 := overlaps 0 (by unfold Region.Contains; decide)
example (m : DataMemory 16) : ¬ Valid demo m 1016 := outside (by decide)

end NormANN.Source.Tests.Oracle
