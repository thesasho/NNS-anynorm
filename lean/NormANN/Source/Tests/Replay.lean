import NormANN.Spec

namespace NormANN.Source.Tests
open WordRam

structure Replay (w : Nat) where
  state : Machine w
  steps : Nat
  calls : Nat
  reason : StopReason
  reads : Array Nat

/-- Concrete fixtures only. Use tick for every instruction, materializing
    register snapshots and the last write to each address so the interpreter
    need not recurse through thousands of nested updates. -/
def replay (p : NormANN.Program) (oracle : Tuple d → ℤ) (ρ : RandomMemory w)
    (fuel : Nat) (start : Machine w) : Replay w := Id.run do
  let mut s := start
  let mut writes : Std.HashMap Nat (Word w) := {}
  let mut calls := 0
  let mut reads := #[]
  for i in [:fuel] do
    if i % 64 == 0 then
      let regs := Array.ofFn s.regs
      s := {s with regs := fun j => regs[j.val]!, mem := fun a => writes.getD a.toNat (start.mem a)}
    match tick p oracle ρ s with
    | .halt => return ⟨s,i+1,calls,.halted,reads⟩
    | .fault f => return ⟨s,i,calls,.fault f,reads⟩
    | .next t event =>
      if isPort p s.pc then calls := calls+1
      if let some (.randomRead a _) := event then reads := reads.push a.toNat
      if let some (.dataWrite a v) := event then writes := writes.insert a.toNat v
      s := t
  return ⟨s,fuel,calls,.fuelExhausted,reads⟩

end NormANN.Source.Tests
