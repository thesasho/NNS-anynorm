import RamLang.Syntax
import WordRam.Machine

namespace RamLang
open WordRam

abbrev Locals (w : Nat) := List (Option (Word w))

inductive RuntimeError where
  | undefinedFunction (id : FunctionId)
  | wrongArity
  | uninitialized (id : Local)
  | invalidDestination (id : Local)
  | missingReturn
  deriving DecidableEq, Repr

def Atom.eval (locals : Locals w) : Atom → Except RuntimeError (Word w)
  | .literal n => .ok (word w n)
  | .local id => requireSome (.uninitialized id) ((locals[id]?).join)

def writeLocal (locals : Locals w) (id : Local) (v : Word w) :
    Except RuntimeError (Locals w) :=
  if id < locals.length then .ok (locals.set id (some v))
  else .error (.invalidDestination id)

def Condition.eval (locals : Locals w) (c : Condition) : Except RuntimeError Bool := do
  return c.comparison.test (← c.left.eval locals) (← c.right.eval locals)

/-- Both source operands are read before any destination update. -/
def Primitive.eval (rho : RandomMemory w) (locals : Locals w) (mem : DataMemory w) :
    Primitive → Except RuntimeError (Locals w × DataMemory w × Option (Access w))
  | .move d x => do
    return (← writeLocal locals d (← x.eval locals), mem, none)
  | .binary d op x y => do
    let left ← x.eval locals
    let right ← y.eval locals
    return (← writeLocal locals d (op.eval left right), mem, none)
  | .load d a => do
    let address ← a.eval locals
    return (← writeLocal locals d (mem address), mem, some (.dataRead address (mem address)))
  | .store a x => do
    let address ← a.eval locals
    let value ← x.eval locals
    return (locals, update mem address value, some (.dataWrite address value))
  | .random d a => do
    let address ← a.eval locals
    return (← writeLocal locals d (rho address), mem, some (.randomRead address (rho address)))

inductive Flow (w : Nat) where
  | next (locals : Locals w)
  | returned (value : Word w)
  | exhausted
  deriving DecidableEq, Repr

def Flow.stops : Flow w → Prop
  | .next _ => False
  | _ => True

def Flow.continues : Flow w → Bool
  | .next _ => true
  | _ => false

end RamLang
