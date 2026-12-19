import NormANN.Source.Proof.Attempt

namespace NormANN.Source
open RamLang

/-- A linked table keeps every source function at its assembled index.
    Peel off each private module once, then reuse the shared library proof. -/
structure Includes (p : Port.Program) (b : Bundle) : Prop where
  get (i : Nat) (hi : i < b.functions.size := by decide) :
    p.table.functions[i]? = some b.functions[i]

variable {p : Port.Program} {b : Bundle}

theorem Includes.here (h : p.table.functions = b.functions) : Includes p b := by
  constructor
  intro i hi
  rw [h,Array.getElem?_eq_getElem hi]

theorem Includes.base {fs docs} (h : Includes p (b.extend fs docs)) : Includes p b := by
  constructor
  intro i hi
  have lt : i < (b.extend fs docs).functions.size := by simp only [Bundle.extend,Array.size_append]; omega
  rw [h.get i lt]
  simp only [Bundle.extend,Array.getElem_append_left hi]

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

theorem Includes.arithmetic (h : Includes p Algorithm.arithmetic) (id : p.id = 1) :
    Arithmetic.Library p := by
  have s : Includes p Algorithm.sizing := h.base
  have o : Includes p Algorithm.oracle := s.base
  have w : Includes p Algorithm.wide := o.base
  exact ⟨⟨id,s.get 2,s.get 3,s.get 4,s.get 5⟩,w.get 0,h.get 6,h.get 7,h.get 8,h.get 9,
    h.get 10,h.get 11,h.get 12,h.get 13⟩

theorem Includes.distance (h : Includes p Algorithm.distance) (id : p.id = 1) :
    Distance.Library p :=
  ⟨h.base.arithmetic id,h.get 14,h.get 15,h.get 16,h.get 17,h.get 18,h.get 19⟩

theorem Includes.objective (h : Includes p Algorithm.objective) (id : p.id = 1) :
    Objective.Library p :=
  ⟨h.base.distance id,h.get 20,h.get 21,h.get 22,h.get 23,h.get 24,h.get 25,h.get 26⟩

end NormANN.Source
