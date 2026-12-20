import NormANN.Source.Tests.Filter
import NormANN.Source.Proof.SampleNode

namespace NormANN.Source.Tests.Sampling
open WordRam RamLang
set_option maxRecDepth 50000
set_option maxHeartbeats 25000000

def fixture := ram_module TestSample after Algorithm.sampling {
  fn exercise() {
    return sample_node(128, 80, 3, 96, 32, 10);
  }
}

def program := Port.link fixture "exercise"

theorem library : Build.Sampling program := by
  have h : Includes program fixture := Includes.here rfl
  exact Build.sampling h.base rfl

theorem capacity : (Stack.analyze program.table).toOption.map (·[41]?) = some (some 287) := by rfl

def run (x y z result : Word 32) (reads : Array Nat) : Bool :=
  let mem : DataMemory 32 := fun a => if a == 138 then 3 else Filter.mem a
  let ρ : RandomMemory 32 := fun a => match a.toNat with
    | 10 => x
    | 13 => y
    | 16 => z
    | _ => a
  let s : Machine 32 := .initial (fun i => match i.val with
    | 0 => 384
    | 2 => 690
    | _ => 1337) mem
  let r := Tests.replay program.compile (fun t : Tuple 1 => |t 0|) ρ 300000 s
  r.reason == .halted && r.reads == reads && r.state.regs ABI.sp == 384 &&
    r.state.regs ABI.status == 1 && r.state.regs ABI.result == result &&
    ((List.range 3).all fun i => r.state.mem (word 32 (80+i)) == word 32 i) &&
    (result == 0 || (r.state.mem 34 == 1 && r.state.mem 36 == word 32 reads.back!))

#guard run 5 3 3 2 #[10,11,12]
#guard run 3 0 1 2 #[10,13,14,15,16,17,18]
#guard run 7 3 3 0 #[10,13,16]

end NormANN.Source.Tests.Sampling
