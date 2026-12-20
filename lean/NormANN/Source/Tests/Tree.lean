import NormANN.Source.Tests.Filter
import NormANN.Source.Proof.Grow

namespace NormANN.Source.Tests.Tree
open WordRam RamLang
set_option maxRecDepth 50000
set_option maxHeartbeats 25000000

def fixture := ram_module TestTree after Algorithm.tree {
  fn exercise(len) {
    if (len == 5) {
      store(32, 1);
      store(33, 1);
      store(34, 0);
      let head = fork(128, 32, 96, 80, 10, 0, 3);
      return grow(128, head);
    }
    return grow(128, enqueue(32, 80, 96, len, 10, 0));
  }
}

def program := Port.link fixture "exercise"

theorem library : Build.Trees program := by
  have h : Includes program fixture := Includes.here rfl
  exact Build.trees h.base rfl

theorem capacity : (Stack.analyze program.table).toOption.map (·[46]?) = some (some 308) := by rfl

def run (len : Word 32) (reads : Array Nat) (cells : List (Nat × Word 32)) : Bool :=
  let mem : DataMemory 32 := fun a => if a == 138 then 1 else Filter.mem a
  let ρ : RandomMemory 32 := fun _ => if len == 3 then 3 else 0
  let s : Machine 32 := .initial (fun i => match i.val with
    | 0 => 384
    | 2 => 705
    | 12 => len
    | _ => 1337) mem
  let r := Tests.replay program.compile (fun t : Tuple 1 => |t 0|) ρ 300000 s
  r.reason == .halted && r.reads == reads && r.state.regs ABI.sp == 384 &&
    r.state.regs ABI.status == 1 && r.state.regs ABI.result == 0 &&
    ((List.range 16).all fun i => r.state.mem (word 32 i) == mem (word 32 i)) &&
    cells.all fun (i,v) => r.state.mem (word 32 i) == v

#guard run 0 #[] [(32,0)]
#guard run 1 #[] [(32,1),(33,0)]
#guard run 3 #[10] [(32,0)]
-- A center with another center on the left and a pending empty job on the right.
#guard run 4 #[10,11,12,13,14,15] [(32,2),(33,0),(34,72),(37,2),(38,1),(39,47),(42,0),(47,0),(72,0)]
-- Start from a selected cut with two singleton children and dirty seed words.
#guard run 5 #[] [(32,3),(33,0),(34,52),(35,1337),(36,1337),(37,1),(38,0),(52,1),(53,1)]

end NormANN.Source.Tests.Tree
