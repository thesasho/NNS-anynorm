import RamLang.Compiler.Proofs.Code

namespace RamLang.Compiler
open WordRam ABI

/-- Install an application-specific entry adapter after the linked code and
redirect PC zero to it. Function bodies, saved links and all existing final
addresses remain fixed. The adapter supplies its own charged entry convention. -/
def withEntry (code : WordRam.Program R) (adapter : List (Instr R)) : WordRam.Program R :=
  code.setIfInBounds 0 (.jump code.size) ++ adapter.toArray

/-- Appending an entry adapter adds precisely its instruction count. -/
theorem withEntry_size (code : WordRam.Program R) (adapter : List (Instr R)) :
    (withEntry code adapter).size = code.size+adapter.length := by simp [withEntry]

/-- Every linked positive-address fragment survives the new entry unchanged. -/
theorem CodeAt.withEntry {code : WordRam.Program R} {pc : Nat} {fragment : List (Instr R)}
    (h : CodeAt code pc fragment) (hp : 0 < pc) (adapter : List (Instr R)) :
    CodeAt (withEntry code adapter) pc fragment := by
  intro i instruction hi
  have hh := h i instruction hi
  have hb := (Array.getElem?_eq_some_iff.mp hh).1
  unfold RamLang.Compiler.withEntry
  rw [Array.getElem?_append_left (by simpa using hb)]
  simpa [Array.getElem?_setIfInBounds_ne (by omega : 0 ≠ pc+i)] using hh

/-- The appended adapter is fetched at the original linked code extent. -/
theorem withEntry_adapter (code : WordRam.Program R) (adapter : List (Instr R)) :
    CodeAt (withEntry code adapter) code.size adapter := by
  intro i instruction hi
  unfold RamLang.Compiler.withEntry
  rw [Array.getElem?_append_right (by simp)]
  simpa using hi

/-- The public PC-zero entry takes one charged jump to the adapter. -/
theorem withEntry_zero (code : WordRam.Program R) (adapter : List (Instr R)) (h : 0 < code.size) :
    (withEntry code adapter)[0]? = some (.jump code.size) := by
  unfold RamLang.Compiler.withEntry
  rw [Array.getElem?_append_left (by simpa using h)]
  exact Array.getElem?_setIfInBounds_self_of_lt h

end RamLang.Compiler
