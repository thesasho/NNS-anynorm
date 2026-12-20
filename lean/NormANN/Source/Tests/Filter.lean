import NormANN.Source.Tests.Path
import NormANN.Source.Proof.Classify

namespace NormANN.Source.Tests.Filter
open WordRam RamLang
set_option maxRecDepth 50000
set_option maxHeartbeats 25000000

def fixture := ram_module TestFilter after Algorithm.filtering {
  fn exercise(len, anchor, right) {
    if (len == 4096) {
      return balanced(len, anchor, right);
    }
    return choose(128, 80, len, 96, anchor, 32);
  }
}

def program := Port.link fixture "exercise"

theorem library : Build.Filters program := by
  have h : Includes program fixture := Includes.here rfl
  exact Build.filters h.base rfl

theorem capacity : (Stack.analyze program.table).toOption.map (·[38]?) = some (some 248) := by rfl

/-- IDs 0 and 3 coincide, as do 1 and 2. -/
def mem : DataMemory 32 := fun a =>
  let i := a.toNat
  if i < 16 then encoded 32 (if i < 4 || i ≥ 12 then 0 else -4) ⟨i%4,by omega⟩
  else if 80 ≤ i && i < 84 then word 32 (i-80)
  else Path.memory 777 777 2 a

def run (len anchor right result : Word 32) (out : List (Word 32)) : Bool :=
  let s : Machine 32 := .initial (fun i => match i.val with
    | 0 => 384
    | 2 => 650
    | 12 => len
    | 13 => anchor
    | 14 => right
    | _ => 1337) mem
  let r := Tests.replay program.compile (fun z : Tuple 1 => |z 0|) (zeroMemory 32) 300000 s
  r.reason == .halted && r.state.regs ABI.sp == 384 && r.state.regs ABI.status == 1 &&
    r.state.regs ABI.result == result &&
    ((List.range 4).all fun i => r.state.mem (word 32 (80+i)) == word 32 i) &&
    ((List.range out.length).map fun i => r.state.mem (word 32 (96+i))) == out

#guard run 4096 4095 1 3 []
#guard run 4096 0 4096 0 []
#guard run 4096 4096 0 0 []
#guard run 4 0 0 2 [1,2]
#guard run 1 0 0 2 []
#guard run 3 0 0 0 [0,1,2]

end NormANN.Source.Tests.Filter
