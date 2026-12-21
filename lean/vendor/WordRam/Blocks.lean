import WordRam.Properties
import WordRam.Regions

namespace WordRam

/-- Per-access permissions compose without discarding rejected or partial work. -/
structure AccessPolicy (w : Nat) where
  read : Addr w → Prop
  write : Addr w → Prop
  random : Addr w → Prop

def AccessPolicy.Allows (p : AccessPolicy w) : Access w → Prop
  | .dataRead a _ => p.read a
  | .dataWrite a _ => p.write a
  | .randomRead a _ => p.random a

def AccessPolicy.AllowsTrace (p : AccessPolicy w) (log : List (Access w)) : Prop :=
  ∀ e ∈ log, p.Allows e

@[simp] theorem AccessPolicy.allowsTrace_append (p : AccessPolicy w) :
    p.AllowsTrace (a ++ b) ↔ p.AllowsTrace a ∧ p.AllowsTrace b := by
  simp [AllowsTrace, List.mem_append, or_imp, forall_and]

variable {w R : Nat} {p : Program R} {rho : RandomMemory w}
  {s t : State w R} {k : Nat} {log : List (Access w)} {a : Addr w}
  {policy : AccessPolicy w}

theorem Steps.frame (h : Steps p rho k s t log)
    (ha : a ∉ log.filterMap Access.writeAddress) : t.mem a = s.mem a := by
  have hr := run_frame p rho k s a
  simpa [h.exhausted] using hr (by simpa [h.exhausted] using ha)

theorem Steps.frame_of_policy (h : Steps p rho k s t log)
    (hp : policy.AllowsTrace log) (ha : ¬ policy.write a) : t.mem a = s.mem a := by
  apply h.frame
  intro hm
  obtain ⟨e, he, ha'⟩ := List.mem_filterMap.mp hm
  have := hp e he
  cases e <;> simp_all [Access.writeAddress, AccessPolicy.Allows]

end WordRam
