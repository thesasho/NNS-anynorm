import NormANN.Source.Compiler.Run

namespace NormANN.Source.Port

open Lean Meta Elab Tactic in
elab "run_locals" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let target ← withReducible (whnf target)
  let args := target.getAppArgs
  unless target.isAppOfArity ``Run 12 do throwError "expected a Run goal"
  let locals ← RamLang.DSL.localSpine args[5]!
  let next ← goal.change (mkAppN target.getAppFn (args.set! 5 locals))
  replaceMainGoal [next]

macro "run_pure" : tactic =>
  `(tactic| (run_locals; apply Run.seq; exact Run.pure (Eval.primitive (event := none) rfl)))

macro "run_math" eq:term : tactic =>
  `(tactic| (run_locals; apply Run.seq; exact Run.pure (Eval.binary rfl rfl $eq rfl)))

macro "run_read" allowed:term " eqn " eq:term : tactic =>
  `(tactic| (run_locals; apply Run.seq; exact Run.read rfl $allowed $eq rfl))

macro "run_write" allowed:term " eqn " eq:term : tactic =>
  `(tactic| (run_locals; apply Run.seq; exact Run.write rfl $allowed rfl $eq))

macro "run_call" lookup:term " with_id " reg:term " with_room " room:term " using " body:term : tactic =>
  `(tactic| (run_locals; apply Run.seq; exact Run.call $lookup $reg rfl rfl $room $body rfl))

end NormANN.Source.Port
