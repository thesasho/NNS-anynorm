import RamLang.DSL.Elaborate

/-!
A module extends an existing function table. Appending bodies keeps every
previous function ID stable, including the IDs in previously checked calls.
-/
namespace NormANN.Source
open RamLang

structure Bundle where
  functions : Array RamLang.Function

namespace Bundle

def empty : Bundle := ⟨#[]⟩

def extend (base : Bundle) (fs : Array RamLang.Function) : Bundle :=
  ⟨base.functions ++ fs⟩

def signatures (b : Bundle) : List (String × Nat) :=
  b.functions.toList.map fun f => (f.name, f.parameters.length)

/-- An unknown entry gives an out-of-range index, rejected by Port.validate. -/
def program (b : Bundle) (entry : String) : RamLang.Program :=
  ⟨b.functions, b.functions.toList.findIdx (·.name == entry)⟩

end Bundle

namespace Frontend
open Lean Elab Term

/-- Read the signature list by reduction. No evaluation of user code or
    runtime reference to the elaborator is needed to link a bundle. -/
partial def readSignatures (e : Expr) : MetaM (List (String × Nat)) := do
  let e ← Meta.whnf e
  if e.isAppOf ``List.nil then return []
  unless e.isAppOfArity ``List.cons 3 do throwError "expected a concrete RamLang module"
  let pair ← Meta.whnf e.getAppArgs[1]!
  unless pair.isAppOfArity ``Prod.mk 4 do throwError "invalid function signature"
  let some name := Meta.getStringValue? (← Meta.whnf pair.getAppArgs[2]!)
    | throwError "expected a literal function name"
  let some arity ← Meta.getNatValue? (← Meta.whnf pair.getAppArgs[3]!)
    | throwError "expected a literal function arity"
  return (name, arity) :: (← readSignatures e.getAppArgs[2]!)

private def link (group : TSyntax `ident) (base : Expr) (decls : Array Syntax) :
    TermElabM Expr := do
  let prior ← readSignatures (mkApp (Lean.mkConst ``Bundle.signatures) base)
  let table := prior ++ (← DSL.signatures decls)
  if let some name := RamLang.duplicate (table.map Prod.fst) then
    throwErrorAt group "duplicate function '{name}'"
  let fs ← decls.mapM (DSL.function table)
  return mkApp2 (Lean.mkConst ``Bundle.extend) base (toExpr fs)

syntax "ram_module " ident (" after " ident)? " {" ramFn* "}" : term

elab_rules : term
  | `(ram_module $group:ident $[after $prior:ident]? { $decls:ramFn* }) => do
    let base ← match prior with
      | some name => elabTermEnsuringType name (some (Lean.mkConst ``Bundle))
      | none => pure (Lean.mkConst ``Bundle.empty)
    link group base decls

end Frontend
end NormANN.Source
