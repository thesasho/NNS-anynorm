import RamLang.Compiler.Link

namespace NormANN.Source.Stack
open RamLang RamLang.Compiler

/-- Additional simultaneous frame words. Repeated loop visits reuse the same stack. -/
def need (cost : Nat → Nat) : Stmt → Nat
  | .seq a b | .ite _ a b => max (need cost a) (need cost b)
  | .while _ a => need cost a
  | .call _ id _ => cost id
  | _ => 0

def words (table : Array Nat) (id : Nat) := table[id]?.getD 0

def step (p : RamLang.Program) (table : Array Nat) : Array Nat :=
  p.functions.map fun f => f.frameSize + need (words table) f.body

/-- Start at zero and add one level of callees per round. At most n levels
    are possible along an acyclic path in a table of n functions. -/
def levels (p : RamLang.Program) : Nat → Array Nat
  | 0 => #[]
  | n+1 => step p (levels p n)

/-- A checked fixed point ranks each caller strictly above every callee.
    Function validity, including indices, is checked by the ordinary compiler. -/
def analyze (p : RamLang.Program) : Except String (Array Nat) :=
  let table := levels p p.functions.size
  if table = step p table then .ok table
  else .error "cyclic RamLang call graph"

end NormANN.Source.Stack
