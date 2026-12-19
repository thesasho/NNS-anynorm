import RamLang.DSL.Elaborate

/-!
A module extends an existing function table. Appending bodies keeps every
previous function ID stable, including the IDs in previously checked calls.
Source locations are collected from tokens in the same quotation.
-/
namespace NormANN.Source
open RamLang

structure Listing where
  group : String
  name : String
  firstLine : Nat
  lines : List Nat
  text : String
  deriving Repr, DecidableEq, Lean.ToExpr

structure Bundle where
  functions : Array RamLang.Function
  listings : Array Listing

namespace Bundle

def empty : Bundle := ⟨#[], #[]⟩

def extend (base : Bundle) (fs : Array RamLang.Function) (docs : Array Listing) : Bundle :=
  ⟨base.functions ++ fs, base.listings ++ docs⟩

def signatures (b : Bundle) : List (String × Nat) :=
  b.functions.toList.map fun f => (f.name, f.parameters.length)

/-- An unknown entry gives an out-of-range index, rejected by RamLang.check. -/
def program (b : Bundle) (entry : String) : RamLang.Program :=
  ⟨b.functions, b.functions.toList.findIdx (·.name == entry)⟩

/-- Run the ordinary checker over the entire final table before exposing
    a linked entry. The kernel checks the concrete proof at each use. -/
def link (b : Bundle) (entry : String)
    (_valid : RamLang.WellFormed (b.program entry) := by rfl) : RamLang.Program :=
  b.program entry

/-- Equality of the whole function preserves the local layout, arity, body
    and every call target, even when the two public entry IDs differ. -/
theorem lookup_extend {b : Bundle} {i : Nat} {f : RamLang.Function}
    (h : b.functions[i]? = some f) (fs : Array RamLang.Function)
    (docs : Array Listing) (entry : String) :
    ((b.extend fs docs).program entry).functions[i]? = some f := by
  exact (Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp h).choose).trans h

end Bundle

namespace Frontend
open Lean Elab Term

/-- Read the signature list by reduction. No evaluation of user code or
    runtime reference to the elaborator is needed to link a bundle. -/
private partial def readSignatures (e : Expr) : MetaM (List (String × Nat)) := do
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

/-- Ignore whitespace and Lean comments, including nested block comments.
    Only physical lines containing a token of a declaration count. -/
private partial def tokenLines (file : FileMap) (stx : Syntax) : List Nat :=
  match stx with
  | .node _ _ args => args.toList.flatMap (tokenLines file)
  | .missing => []
  | _ => stx.getPos?.toList.map fun p => (file.toPosition p).line

private def listing (group name : String) (stx : Syntax) : TermElabM Listing := do
  let file ← getFileMap
  let some start := stx.getPos? | throwErrorAt stx "missing source start"
  let some stop := stx.getTailPos? | throwErrorAt stx "missing source end"
  return ⟨group, name, (file.toPosition start).line, (tokenLines file stx).eraseDups,
    file.source.extract start stop⟩

private def link (group : TSyntax `ident) (base : Expr) (decls : Array Syntax) :
    TermElabM Expr := do
  let prior ← readSignatures (mkApp (Lean.mkConst ``Bundle.signatures) base)
  let table := prior ++ (← DSL.signatures decls)
  if let some name := RamLang.duplicate (table.map Prod.fst) then
    throwErrorAt group "duplicate function '{name}'"
  let fs ← decls.mapM (DSL.function table)
  let docs ← (decls.zip fs).mapM fun (stx, f) => listing group.getId.toString f.name stx
  return mkApp3 (Lean.mkConst ``Bundle.extend) base (toExpr fs) (toExpr docs)

syntax "ram_module " ident (" after " ident)? " {" ramFn* "}" : term

elab_rules : term
  | `(ram_module $group:ident $[after $prior:ident]? { $decls:ramFn* }) => do
    let base ← match prior with
      | some name => elabTermEnsuringType name (some (Lean.mkConst ``Bundle))
      | none => pure (Lean.mkConst ``Bundle.empty)
    link group base decls

end Frontend
end NormANN.Source
