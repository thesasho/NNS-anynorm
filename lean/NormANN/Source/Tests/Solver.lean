import NormANN.Source.Tests.Replay
import NormANN.Source.Proof.Numerical
import NormANN.Source.Compiler.PortLink

namespace NormANN.Source.Tests.Solver
open WordRam RamLang Source.Solver

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

def examples := ram_module Examples after Algorithm.solver {
  fn exercise(ctx, mode, value) {
    if (mode == 0) {
      return paint(ctx, 0, 0, 16);
    }
    if (mode == 1) {
      return solve(ctx, 0, 0, 0, 16, value, 40);
    }
    return mark(128, 1, 256, value, 0);
  }
}

def program := Port.link examples "exercise"

theorem library : Library program := by
  have h : Includes program examples := Includes.here rfl
  exact h.base.solver rfl

theorem capacities : (Stack.analyze program.table).toOption.map (·[34]?) = some (some 204) := by rfl

/-- A reduced two-axis solver. The first draw is tied, the next succeeds,
    and the next iteration starts at word 56, skipping the remaining draws.
    At zero retries both scales must use the fallback signs. -/
def run (mode : Nat) (value : Word 128) :=
  let mem : DataMemory 128 := fun p =>
    if p.toNat < 8 then 0
    else if 16 ≤ p.toNat && p.toNat < 96 then
      if p.toNat == 19 || p.toNat == 57 then 3 else 0
    else match p.toNat with
      | 129 | 134 => 2
      | 131 | 141 | 142 => 1
      | 132 => 128
      | 135 => if mode == 0 then 0 else 1
      | 143 | 144 | 145 | 146 => 0
      | _ => 777
  let s : Machine 128 := .initial (fun i => match i.val with
    | 0 => 384
    | 2 => 620
    | 12 => 128
    | 13 => word 128 mode
    | 14 => value
    | _ => 1337) mem
  Tests.replay program.compile (fun t : Tuple 2 => max |t 0| |t 1|) (zeroMemory 128) 1200000 s

def correct (r : Replay 128) (k : Nat) (result : Word 128) : Bool :=
  r.reason == .halted && r.calls == k && r.state.regs ABI.sp == 384 &&
    r.state.regs ABI.status == 1 && r.state.regs ABI.result == result

#guard correct (run 2 (-1)) 0 1
#guard correct (run 2 0) 0 (-1)
#guard correct (run 2 1) 0 (-1)
#guard correct (run 0 0) 1 1
#guard let r := run 1 2
       correct r 15 1 && r.state.mem 122 == 0 && (r.state.mem 123).toInt == -2048 &&
         (r.state.mem 127).toInt == 32720*256 && r.state.mem 57 == 3

end NormANN.Source.Tests.Solver
