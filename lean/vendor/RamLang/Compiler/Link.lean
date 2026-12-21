import RamLang.Compiler.Lower

namespace RamLang.Compiler
open WordRam ABI

structure FunctionLayout where
  entry : Nat
  extent : Nat
  frameWords : Nat
  deriving DecidableEq, Repr

/-- Four explicit register values keep executable definitions free of proof axioms. -/
def entryArgument (i : Nat) : Reg registers :=
  (#[⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩] : Array (Reg registers))[i]?.getD
    ⟨12, by decide⟩

def entryArguments (arity : Nat) : Code :=
  (List.range arity).flatMap (fun i =>
    [.add address (.reg sp) (.imm (2+i)), .store (.reg address) (.reg (entryArgument i))])

end RamLang.Compiler
