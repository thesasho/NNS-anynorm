import NormANN.Source.Compiler.Modules
import NormANN.Source.Compiler.Stack

namespace NormANN.Source
open RamLang

/-- The signature has no RamLang implementation. Plain compilation fails
    its mandatory-return check. Only the oracle linker supplies this body. -/
def normDecl : RamLang.Function := ⟨"norm", ["buffer"], [], .skip⟩

namespace Frontend
open Lean Elab Term

declare_syntax_cat ramExternal
syntax "fn " ident "(" ident ")" ";" : ramExternal
syntax "ram_extern " ident " after " ident " {" ramExternal "}" : term

elab_rules : term
  | `(ram_extern $group:ident after $prior:ident { $decl:ramExternal }) => do
    let `(ramExternal| fn $name:ident($arg:ident);) := decl | throwUnsupportedSyntax
    unless name.getId == `norm && arg.getId == `buffer do
      throwErrorAt name "the only external signature is norm(buffer)"
    let base ← elabTermEnsuringType prior (some (Lean.mkConst ``Bundle))
    let table ← readSignatures (mkApp (Lean.mkConst ``Bundle.signatures) base)
    if table.any (·.1 == "norm") then throwErrorAt name "duplicate function 'norm'"
    let doc ← listing group.getId.toString "norm" decl
    return mkApp3 (Lean.mkConst ``Bundle.extend) base (toExpr #[normDecl]) (toExpr #[doc])

end Frontend

namespace Port

/-- The external signature and all ordinary functions are checked in a
    single table. The entry must be a defined routine with the ordinary ABI. -/
def validate (p : RamLang.Program) (id : Nat) : Except CheckError Unit := do
  if let some name := duplicate (p.functions.toList.map (·.name)) then
    throw (.duplicateFunction name)
  let entry ← requireSome (.undefinedFunction p.entry) p.functions[p.entry]?
  if entry.parameters.length > 4 then throw (.entryArity entry.parameters.length)
  if p.entry == id then throw (.missingReturn entry.name)
  for f in p.functions do
    if f != normDecl then checkFunction p f

structure Program where
  table : RamLang.Program
  id : Nat
  external : table.functions[id]? = some normDecl
  checked : validate table id = .ok ()
  acyclic : Stack.analyze table = .ok (Stack.levels table table.functions.size)

def link (b : Bundle) (entry : String)
    (external : b.functions[b.functions.toList.findIdx (·.name == "norm")]? = some normDecl := by rfl)
    (checked : validate (b.program entry) (b.functions.toList.findIdx (·.name == "norm")) =
      .ok () := by rfl)
    (acyclic : Stack.analyze (b.program entry) =
      .ok (Stack.levels (b.program entry) b.functions.size) := by rfl) : Program :=
  ⟨b.program entry, _, external, checked, acyclic⟩

end Port
end NormANN.Source
