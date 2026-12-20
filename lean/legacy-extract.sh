#!/usr/bin/env bash
# Print the two programs used by NormANN.Legacy.machines, one instruction per PC.
set -euo pipefail
cd "$(dirname "$0")"
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"

case "${1:-}" in
  ""|--check) ;;
  *) echo "usage: $0 [--check]" >&2; exit 2 ;;
esac

lake build NormANN.Legacy
out=$(mktemp -d .lake/assembly.XXXXXXXX)
trap 'rm -rf "$out"' EXIT

ASSEMBLY_DIR="$out" lake env lean -DwarningAsError=true --stdin <<'LEAN'
import NormANN.Legacy
open NormANN NormANN.Asm WordRam

def regText (r : R) := "r" ++ toString r.val
def operandText : Op → String
  | .reg r => regText r
  | .imm n => toString n

def instructionText (p : NormANN.Program) (pc : Nat) : Inst → String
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

-- Backward jumps identify the loop heads, including each inlined copy.
-- Comments go on the instruction itself so that line number = PC + 1.
def startupLoops := ["Count dyadic scales", "Compute precision", "Compute tree height",
  "Divide by k for the tree count", "Compute the trial cap"]

def distanceLoops := ["Scan for the maximum absolute difference",
  "Fill the norm buffer", "Compute a signed quotient by bisection"]

def objectiveLoops (point : String) := ["Sum squares at " ++ point,
  "Fill the objective's norm buffer", "Compute a signed quotient by bisection"]

def paintLoops := distanceLoops ++
  ["Evaluate the cut at each scale", "Clear the sum", "Clear the iterate",
   "Run projected descent", "Retry the gradient estimate"] ++
  objectiveLoops "the perturbed point" ++ ["Check the two slopes on each axis"] ++
  objectiveLoops "the forward neighbor" ++ objectiveLoops "the backward neighbor" ++
  ["Accumulate the current iterate", "Project the next iterate", "Multiply the midpoint signs"]

def buildLoops := startupLoops ++
  ["Build each tree", "Initialize point IDs", "Process pending nodes in depth-first order",
   "Compute the selector modulus", "Try candidates until acceptance or exhaustion",
   "Copy the random sample", "Keep IDs whose estimated distance exceeds 3R"] ++
  distanceLoops ++ ["Collect the left side of the cut"] ++ paintLoops ++
  ["Collect the right side of the cut"] ++ paintLoops

def queryLoops := startupLoops ++ ["Search trees until a hit", "Follow one path"] ++
  paintLoops ++ distanceLoops

def dump (name : String) (p : NormANN.Program) (loops : List String) : IO Unit := do
  let some dir ← IO.getEnv "ASSEMBLY_DIR" | throw <| IO.userError "Missing output directory"
  let mut heads := #[]
  for h : pc in [:p.code.size] do
    if let .jump target := p.code[pc] then
      if target < pc then heads := heads.push target
  unless heads.size == loops.length do
    throw <| IO.userError s!"Update the {name} loop comments for {heads.size} loops"
  let notes := (0, s!"{name} entry. r0..r5 = n, d, k, B, w, kept") ::
    (heads.qsort (· < ·)).toList.zip loops
  IO.FS.withFile (dir ++ "/" ++ name ++ ".asm") .write fun f => do
    let mut rest := notes
    for h : pc in [:p.code.size] do
      let line := instructionText p pc p.code[pc]
      if let (atPC, note) :: tail := rest then
        if atPC == pc then
          f.putStrLn s!"{line}  # PC {pc}  {note}"
          rest := tail
          continue
      f.putStrLn line
  IO.println s!"{name}.asm  {p.code.size} instructions"

#eval dump "Build" buildProgram buildLoops
#eval dump "Query" queryProgram queryLoops
LEAN

if [[ ${1:-} == --check ]]; then
  # A clean checkout needs only the committed digests. Also catch stale local listings.
  (cd "$out" && sha256sum --check -) < legacy/assembly.sha256
  for file in Build.asm Query.asm; do
    if [[ -e legacy/$file ]]; then
      cmp "legacy/$file" "$out/$file"
      echo "$file matches the Lean export."
    fi
  done
else
  for file in Build.asm Query.asm; do
    mv "$out/$file" "legacy/$file"
  done
fi
