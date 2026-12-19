import NormANN.Source.Proof.Path
import NormANN.Source.Tests.Replay
import NormANN.Source.Compiler.PortLink

namespace NormANN.Source.Tests.Path
open WordRam RamLang Source.Query
set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

def program := Port.link Algorithm.path "search"

theorem library : Library program := by
  have h : Includes program Algorithm.path := Includes.here rfl
  exact ⟨h.base.solver rfl,h.get 35⟩

theorem capacity : (Stack.analyze program.table).toOption.map (·[35]?) = some (some 224) := by rfl

/-- Small hand-placed records. The adjacent and absolute children have
    different point IDs. The reduced fallback parity selects the direction. -/
def memory (tag id levels : Word 32) : DataMemory 32 := fun a =>
  let i := a.toNat
  if i < 12 then
    encoded 32 (if i < 4 then 0 else if i < 8 then -4 else -1) ⟨i%4,by omega⟩
  else match i with
    | 32 => tag
    | 33 => id
    | 34 => 60
    | 35 | 36 => 1337
    | 37 | 60 => 1
    | 38 => 2
    | 61 => 0
    | 100 | 101 | 102 | 103 | 135 => 0
    | 129 | 131 | 141 => 1
    | 132 => 32
    | 134 => levels
    | 139 => 2
    | _ => 777

def search (tag id levels expected : Word 32) (calls : Nat) : Bool :=
  let mem := memory tag id levels
  let s : Machine 32 := .initial (fun i => match i.val with
    | 0 => 384
    | 2 => 608
    | 12 => 128
    | 13 => 100
    | 14 => 32
    | _ => 1337) mem
  let r := Tests.replay program.compile (fun z : Tuple 1 => |z 0|) (zeroMemory 32) 70000 s
  r.reason == .halted && r.calls == calls && r.state.regs ABI.sp == 384 &&
    r.state.regs ABI.status == 1 && r.state.regs ABI.result == expected &&
    (List.range 104).all fun i => r.state.mem (word 32 i) == mem (word 32 i)

#guard search 0 1 2 0 0
#guard search 1 2 2 3 1
#guard search 1 1 2 0 1
#guard search 2 0 2 1 1
#guard search 2 1 2 3 2
#guard search 3 0 1 3 2
#guard search 3 0 2 1 2

end NormANN.Source.Tests.Path
