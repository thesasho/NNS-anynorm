import RamLang.Compiler.Proofs.EntryArguments

namespace RamLang.Compiler
open WordRam ABI

/-- Public initialization writes status and the outermost saved-fp sentinel. -/
def initialCode : Code := [.mov status (.imm 0),.mov fp (.imm 0)]

def afterInitial (s : State w registers) : State w registers :=
  (s.put status (word w 0)).put fp (word w 0)

variable {w frame arity : Nat} {p : WordRam.Program registers} {rho : RandomMemory w}
  {s : State w registers} {stack : Region}

theorem initial_steps (hc : CodeAt p s.pc initialCode) :
    WordRam.Steps p rho 2 s (afterInitial s) [] := by
  have h₁ : WordRam.Step p rho s (s.put status (word w 0)) none := by
    unfold WordRam.Step WordRam.step
    rw [hc.head]
    rfl
  have h₂ : WordRam.Step p rho (s.put status (word w 0)) (afterInitial s) none := by
    unfold WordRam.Step WordRam.step
    rw [show (s.put status (word w 0)).pc = s.pc+1 from rfl,hc.tail.head]
    rfl
  exact .cons h₁ (.cons h₂ (.refl _))

theorem entryValues_congr {s t : State w registers}
    (h : ∀ i, t.regs (entryArgument i) = s.regs (entryArgument i)) :
    entryValues t arity = entryValues s arity := by
  unfold entryValues
  apply List.map_congr_left
  intro i hi
  exact h i

end RamLang.Compiler
