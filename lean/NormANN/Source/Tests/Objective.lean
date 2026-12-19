import NormANN.Source.Proof.Includes
import NormANN.Source.Tests.Replay
import NormANN.Source.Compiler.PortLink

namespace NormANN.Source.Tests.Objective
open WordRam RamLang Source.Objective
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000

def examples := ram_module Examples after Algorithm.objective {
  fn stencil(ctx, point, draw) {
    return attempt(ctx, point, point, 0, draw);
  }
}

def program := Port.link examples "stencil"

theorem library : Library program := by
  have h : Includes program examples := Includes.here rfl
  exact h.base.objective rfl

theorem capacity : (Stack.analyze program.table).toOption.map (·[26]?) = some (some 145) := by rfl

/-- A reduced two-dimensional stencil with a max norm and nonzero spare
    seed bits. The last buffer contains the backward neighbor on axis 1. -/
def replayTrial (a b : Nat) (expected first last : Word 128) : Bool :=
  let mem : DataMemory 128 := fun p =>
    if p.toNat < 8 then 0
    else match p.toNat with
      | 16 => word 128 (1024+a)
      | 17 => word 128 (2048+b)
      | 56 | 57 | 79 | 80 | 81 | 82 => 0
      | 65 => 2
      | 68 => 128
      | 71 | 78 => 1
      | _ => 777
  let s : Machine 128 := .initial (fun i => match i.val with
    | 0 => 320
    | 2 => 500
    | 12 => 64
    | 13 => 0
    | 14 => 16
    | _ => 1337) mem
  let oracle := fun t : Tuple 2 => max |t 0| |t 1|
  let r := Tests.replay program.compile oracle (zeroMemory 128) (attemptWork 2 1+100) s
  r.reason == .halted && r.calls == 5 && r.state.regs ABI.sp == 320 &&
    r.state.regs ABI.status == 1 && r.state.regs ABI.result == expected &&
    r.state.mem 60 == first && r.state.mem 61 == last &&
    (r.state.mem 62).toInt == -4096*((a:ℤ)+1) && (r.state.mem 63).toInt == -4096*(b:ℤ) &&
    [16,17,56,57,78].all (fun i => r.state.mem i == mem i)

#guard replayTrial 0 3 1 0 2048
#guard replayTrial 3 0 1 2048 0
#guard replayTrial 0 0 0 2048 2048

end NormANN.Source.Tests.Objective
