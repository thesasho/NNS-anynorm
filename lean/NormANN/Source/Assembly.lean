import NormANN.Source.Proof.Inspection

namespace NormANN.Source.Assembly
open WordRam Inspection

def regText (r : Reg 16) := "r" ++ toString r.val
def operandText : Operand 16 → String
  | .reg r => regText r
  | .imm n => toString n

def instructionText (p : NormANN.Program) (pc : Nat) : Instr 16 → String
  | .mov r x => s!"mov {regText r}, {operandText x}"
  | .add r x y => s!"add {regText r}, {operandText x}, {operandText y}"
  | .sub r x y => s!"sub {regText r}, {operandText x}, {operandText y}"
  | .mul r x y => s!"mul {regText r}, {operandText x}, {operandText y}"
  | .mod r x y => s!"mod {regText r}, {operandText x}, {operandText y}"
  | .shr r x y => s!"shr {regText r}, {operandText x}, {operandText y}"
  | .load r a => s!"load {regText r}, [{operandText a}]"
  | .rload r a => s!"rload {regText r}, [{operandText a}]"
  | .store a x => s!"store [{operandText a}], {operandText x}"
  | .branch c x y t =>
    let op := match c with
      | .eq => "beq" | .ne => "bne" | .lt => "blt" | .le => "ble"
    s!"{op} {operandText x}, {operandText y}, {t}"
  | .jump t => s!"jmp {t}"
  | .call r t => s!"call {regText r}, {t}"
  | .jumpReg x => s!"jmpr {operandText x}"
  | .halt => if isPort p pc then "norm" else "halt"

/-- Notes are attached to instructions. Line i+1 always names PC i. -/
def dump (spec : Source.Inspection.Image) (dir file : System.FilePath) : IO Unit := do
  spec.check
  let p := spec.source
  let m := spec.image
  let mut names : Std.HashMap Nat String := {}
  let mut notes : Std.HashMap Nat String := {}
  for f in p.table.functions, l in p.layout 3 do
    names := names.insert l.entry f.name
    notes := notes.insert l.entry s!"fn {f.name}({String.intercalate ", " f.parameters})  frame {l.frameWords}"
  notes := notes.insert 0 s!"{spec.name} entry. r0..r5 = n, d, k, B, w, kept"
  notes := notes.insert 1 "Stack exhaustion"
  notes := notes.insert (p.mark 3) "Signed norm port. r0 = vector address on entry, signed reply on return"
  let adapter := (Adapter.core p).code.size
  notes := notes.insert adapter "Prepare context"
  notes := notes.insert (adapter+(Adapter.prepare p spec.build).length) s!"Reserve {spec.space} stack words"
  notes := notes.insert (m.code.size-1) "Success. Result in r0"
  IO.FS.withFile (dir / file) .write fun out => do
    for h : pc in [:m.code.size] do
      let op := m.code[pc]
      let note := match op with
        | .call _ target => names[target]?.map fun name => s!"call {name}"
        | _ => notes[pc]?
      let line := instructionText m pc op
      match note with
      | some text => out.putStrLn s!"{line}  # PC {pc}  {text}"
      | none => out.putStrLn line

end NormANN.Source.Assembly
