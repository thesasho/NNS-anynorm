import WordRam.Execution

namespace WordRam

/-- The only register possibly changed by an instruction. -/
def Instr.destination : Instr R → Option (Reg R)
  | .mov r _ | .add r _ _ | .sub r _ _ | .mul r _ _ | .mod r _ _
  | .shr r _ _ | .load r _ | .rload r _ | .call r _ => some r
  | _ => none

/-- Compose a continuing block with a terminating continuation, charging its halt. -/
theorem Steps.then_terminates (h : Steps p rho k s t log)
    (ht : TerminatesIn p rho t l u tail) : TerminatesIn p rho s (k+l) u (log++tail) := by
  obtain ⟨n,hl,hs,hh⟩ := ht
  exact ⟨k+n,by omega,h.trans hs,hh⟩

end WordRam
