import NormANN.Source.Compiler.CallSites
import NormANN.Source.Compiler.Stack
import NormANN.Source.Tests.Frontend

namespace NormANN.Source.Tests.Calls
open RamLang

/-- Statement calls, nested expressions, aliased destinations and tail
    position all use the ordinary stack convention. -/
def casesProgram : RamLang.Program := ram_program main {
  fn main(x) {
    touch(x);
    x = plus(plus(x, 3), x);
    return touch(x);
  }
  fn touch(x) { return x; }
  fn plus(x, y) { return x + y; }
}

def image : Compiler.CompiledProgram :=
  match Stack.link casesProgram with
  | .ok (c, _) => c
  | .error _ => ⟨#[], [], 0⟩

theorem linked : Stack.link casesProgram = .ok (image, #[11,3,5]) := by rfl
theorem compiles : Compiler.compile casesProgram = .ok image := (Stack.link_ok linked).1
theorem capacity : Stack.analyze casesProgram = .ok #[11,3,5] := by rfl

theorem all_sites (i : Nat) (f : RamLang.Function) (h : casesProgram.functions[i]? = some f) :
    Compiler.CodeAt image.code (Stack.entryPC image i) Compiler.prologue ∧
    Stack.Sites image.code (Stack.frameWords casesProgram) (Stack.entryPC image)
      image.exhaustion (Stack.entryPC image i + 2) f.body :=
  Stack.compiled_sites compiles h

example : Frontend.callTargets image = [14,79,89,89,79] := by decide

def run :=
  let s : WordRam.State 16 16 := .initial (fun i => WordRam.word 16 (match i.val with
    | 0 => 1000
    | 2 => 1011
    | 12 => 8
    | _ => 60000)) (fun _ => WordRam.word 16 12345)
  WordRam.run image.code (WordRam.zeroMemory 16) 500 s

#guard (run.reason, (run.state.regs ABI.status).toNat, (run.state.regs ABI.result).toNat,
    (run.state.regs ABI.sp).toNat) == (.halted, 1, 19, 1000)

def loopProgram : RamLang.Program := ram_program go {
  fn go(n) {
    while (n != 0) {
      if (n == 1) { return dec(n); }
      n = dec(n);
    }
    return n;
  }
  fn dec(n) { return n - 1; }
}

example : Stack.analyze loopProgram = .ok #[8,4] := by rfl

def cycle : RamLang.Program := ram_program even {
  fn even(n) { return odd(n); }
  fn odd(n) { return even(n); }
}

example : Stack.link cycle = .error "cyclic RamLang call graph" := by rfl

end NormANN.Source.Tests.Calls
