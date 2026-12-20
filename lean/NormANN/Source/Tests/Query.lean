import NormANN.Source.Tests.Path
import NormANN.Source.Proof.Lookup

namespace NormANN.Source.Tests.Forest
open WordRam RamLang

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

def program := Port.link Algorithm.query "lookup"

def last (id result : Word 32) : Bool :=
  let mem : DataMemory 32 := fun a => match a.toNat with
    | 137 => 3
    | 140 => 5
    | 37 => 0
    | 42 => 1
    | 43 => id
    | _ => Path.memory 1 1 2 a
  let s : Machine 32 := .initial (fun i => match i.val with
    | 0 => 384
    | 2 => 618
    | 12 => 128
    | 13 => 100
    | 14 => 32
    | _ => 1337) mem
  let r := Tests.replay program.compile (fun z : Tuple 1 => |z 0|) (zeroMemory 32) 70000 s
  r.reason == .halted && r.calls == 2 && r.state.regs ABI.sp == 384 &&
    r.state.regs ABI.status == 1 && r.state.regs ABI.result == result &&
    (List.range 104).all fun i => r.state.mem (word 32 i) == mem (word 32 i)

#guard last 2 3
#guard last 1 0

end NormANN.Source.Tests.Forest
