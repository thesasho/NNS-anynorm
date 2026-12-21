import NormANN.Source.Compiler.PortContract

namespace RamLang.DSL
open Lean Meta

/-- Normalize a local list's spine without unfolding symbolic word values. -/
partial def localSpine (e : Expr) : MetaM Expr := do
  let e ← whnf e
  if e.isAppOfArity ``List.cons 3 then
    let args := e.getAppArgs
    return mkAppN e.getAppFn #[args[0]!,args[1]!,← localSpine args[2]!]
  else return e

end RamLang.DSL

namespace NormANN.Source.Port.Eval
open WordRam RamLang
variable {p : Port.Program} {e : Env d w} {a b : Atom} {l u : Locals w}
    {m : DataMemory w} {free dst : Nat} {x y v : Word w}

theorem read (ha : a.eval l = .ok x) (hv : m x = v) (hu : writeLocal l dst v = .ok u) :
    Eval p e free (.primitive (.load dst a)) l m (.next u) m [.access (.dataRead x v)]
      (Compiler.primitive (.load dst a)).length 0 := by
  subst v
  exact .primitive (event := some (.dataRead x (m x))) (by
    simp [Primitive.eval,ha,bind,Except.bind,hu,pure,Except.pure])

theorem binary {op : Binary} (ha : a.eval l = .ok x) (hb : b.eval l = .ok y)
    (hv : op.eval x y = v) (hu : writeLocal l dst v = .ok u) :
    Eval p e free (.primitive (.binary dst op a b)) l m (.next u) m []
      (Compiler.primitive (.binary dst op a b)).length 0 := by
  subst v
  exact .primitive (event := none) (by
    simp [Primitive.eval,ha,hb,bind,Except.bind,hu,pure,Except.pure])

theorem storeValue (ha : a.eval l = .ok x) (hb : b.eval l = .ok y) (hv : y = v) :
    Eval p e free (.primitive (.store a b)) l m (.next l) (update m x v)
      [.access (.dataWrite x v)] (Compiler.primitive (.store a b)).length 0 := by
  subst v
  exact .primitive (event := some (.dataWrite x y)) (by
    simp [Primitive.eval,ha,hb,bind,Except.bind,pure,Except.pure])

/- Collapse chains of local writes without unfolding the symbolic words. -/
open Lean Meta Elab Tactic in
elab "port_locals" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← whnf (← goal.getType)
  let args := target.getAppArgs
  unless target.isAppOfArity ``Eval 13 do throwError "expected a Port.Eval goal"
  let locals ← RamLang.DSL.localSpine (← instantiateMVars args[6]!)
  let next ← goal.change (mkAppN target.getAppFn (args.set! 6 locals))
  replaceMainGoal [next]

/-- Reduce one pure instruction, retaining a mathematical word result for
    the next statement. Leave control flow and all calls to the proof. -/
macro "port_math" eq:term : tactic =>
  `(tactic| (port_locals; apply Eval.sequence; exact Eval.binary rfl rfl $eq rfl))

macro "port_read" eq:term : tactic =>
  `(tactic| (port_locals; apply Eval.sequence; exact Eval.read rfl $eq rfl))

macro "port_store" eq:term : tactic =>
  `(tactic| (port_locals; apply Eval.sequence; exact Eval.storeValue rfl rfl $eq))

macro "port_pure" : tactic =>
  `(tactic| (port_locals; apply Eval.sequence; exact Eval.primitive (event := none) rfl))

/-- Compose a concrete callee evaluation with an ordinary two-argument
    call. The source checker resolves function IDs and the proof supplies
    the lookup, capacity, and non-externality facts. -/
macro "port_call₂ " lookup:term " with_id " reg:term " with_args " values:term
    " with_room " capacity:term " using " body:term : tactic =>
  `(tactic| (port_locals; apply Eval.sequence
             exact Eval.call (values := $values) $lookup $reg rfl rfl $capacity $body rfl))

end NormANN.Source.Port.Eval
