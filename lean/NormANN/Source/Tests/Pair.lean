import NormANN.Source.Proof.BuildMachine
import NormANN.Source.Proof.QueryMachine
import NormANN.Source.Tests.Replay

namespace NormANN.Source.Tests.Pair
open WordRam
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

/-- Exercise both six-register adapters at full tuning on a singleton.
    The width satisfies the uniform room condition. The general width
    theorem gives a sufficient bound for all inputs. -/
def singleton : Bool :=
  let s : Shape := ⟨1,1,2,1,32768,by decide,by decide,by decide,by decide,by decide⟩
  let oracle := fun z : Tuple 1 => |z 0|
  let input : DataMemory 32768 := fun a => if a.toNat < 4 then 0 else 777
  let b := replay buildProgram oracle (fun _ => 42) 50000 (s.start 0 input)
  let mem : DataMemory 32768 := fun a =>
    if a.toNat < s.keep then b.state.mem a else if a.toNat < s.keep+4 then 0 else 999
  let q := replay queryProgram oracle (fun _ => 1337) 800000 (s.start s.keep mem)
  b.reason == .halted && b.state.regs 0 == word 32768 s.keep && b.reads.isEmpty && b.calls == 0 &&
    ((List.range 7).all fun i => b.state.mem (word 32768 (root 1 1 2 i)) == 1 &&
      b.state.mem (word 32768 (root 1 1 2 i+1)) == 0) &&
    q.reason == .halted && q.state.regs 0 == 1 && q.reads.isEmpty && q.calls == 1

#guard singleton

end NormANN.Source.Tests.Pair
