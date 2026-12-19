import RamLang.DSL.Derive

/-! The first stack example and negative tests for the C-like frontend. -/
namespace NormANN.Source.Tests.Frontend
open RamLang

def exampleProgram : RamLang.Program := ram_program main {
  fn main(x, y, width) {
    let z = carry(x, y, width);
    return carry(z, y, width);
  }
  fn carry(x, y, width) {
    let k = width >> 1;
    let bias = ((0 - 1) >> 1) + 1;
    return ((x + bias) >> k) - (bias >> k) + y;
  }
}

def compiled : Compiler.CompiledProgram :=
  match Compiler.compile exampleProgram with
  | .ok c => c
  | .error _ => ⟨#[], [], 0⟩

theorem compiles : Compiler.compile exampleProgram = .ok compiled := by rfl

theorem frames : compiled.functions.map (·.frameWords) = [7, 14] := by rfl

/-- The wrapper enters main. Both helper calls enter the same frame-allocating routine. -/
def callTargets (c : Compiler.CompiledProgram) :=
  c.code.toList.filterMap fun i => match i with
    | .call _ pc => some pc
    | _ => none

example : callTargets compiled = [18, 68, 68] := by decide

/-- Exercise a negative first operand and arbitrary nonzero initial stack contents. -/
def runWith (capacity : Nat) :=
  let s : WordRam.State 16 16 := .initial (fun i => WordRam.word 16 (match i.val with
    | 0 => 1000
    | 2 => 1000 + capacity
    | 12 => 65535
    | 13 => 5
    | 14 => 16
    | _ => 55000)) (fun _ => WordRam.word 16 65535)
  let r := WordRam.run compiled.code (WordRam.zeroMemory 16) 1000 s
  (r.reason, (r.state.regs ABI.status).toNat, (r.state.regs ABI.result).toNat)

#guard runWith 21 == (.halted, 1, 5)
#guard runWith 20 == (.halted, 2, 55000)

/-- error: uninitialized local 'value' in function 'main' -/
#guard_msgs in
#check ram_program main { fn main() { let value; return value; } }

/-- error: duplicate local 'n' (shadowing is not supported) -/
#guard_msgs in
#check ram_program main { fn main(n) { let n = 2; return n; } }

/-- error: function 'helper' expects 1 arguments, got 0 -/
#guard_msgs in
#check ram_program main {
  fn main() { return helper(); }
  fn helper(x) { return x; }
}

/-- error: function 'main' does not return on every path -/
#guard_msgs in
#check ram_program main { fn main(n) { if (n == 0) { return 0; } } }

end NormANN.Source.Tests.Frontend
