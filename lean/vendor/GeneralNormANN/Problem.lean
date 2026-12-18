import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.NormNum

namespace GeneralNormANN

/-- Legal scalar values have canonical fixed-width codes. The semantic space may also
contain values outside this alphabet. -/
structure Alphabet (X : Type*) (bits : ℕ) where
  legal : Set X
  legalCodes : Set (Fin (2 ^ bits))
  code : legal ≃ legalCodes

def Alphabet.encode {X bits} (a : Alphabet X bits) {d : ℕ} (x : Fin d → a.legal) :
    Fin d → a.legalCodes := fun i => a.code (x i)

def Alphabet.decode {X bits} (a : Alphabet X bits) {d : ℕ} (u : Fin d → a.legalCodes) :
    Fin d → a.legal := fun i => a.code.symm (u i)

@[simp] theorem Alphabet.decode_encode {X bits d} (a : Alphabet X bits) (x : Fin d → a.legal) :
    a.decode (a.encode x) = x := funext fun _ => a.code.symm_apply_apply _

@[simp] theorem Alphabet.encode_decode {X bits d} (a : Alphabet X bits) (u : Fin d → a.legalCodes) :
    a.encode (a.decode u) = u := funext fun _ => a.code.apply_symm_apply _

abbrev Dataset (X : Type*) (n : ℕ) := Fin n → X

variable {X : Type*} [PseudoMetricSpace X] {n : ℕ}

def Witness (P : Dataset X n) (q : X) (r : ℝ) (i : Fin n) : Prop := dist q (P i) ≤ r

def Promised (P : Dataset X n) (q : X) (r : ℝ) : Prop := ∃ i, Witness P q r i

/-- The query receives only the index and the query point. -/
structure Scheme (X I : Type*) (n : ℕ) where
  build : Dataset X n → PMF I
  query : I → X → Option (Fin n)

open scoped ENNReal

structure Correct {I : Type*} (scheme : Scheme X I n) (r c : ℝ) (success : ℝ≥0∞) : Prop where
  positiveRadius : 0 < r
  approximation : 1 ≤ c
  sound : ∀ P q idx, idx ∈ (scheme.build P).support →
    ∀ i, scheme.query idx q = some i → Witness P q (c*r) i
  complete : ∀ P q, Promised P q r →
    success ≤ (scheme.build P).toOuterMeasure {idx | (scheme.query idx q).isSome}

/-- Evaluate one threshold test per visited ID and stop on the first hit. -/
def scan {ι : Type*} (test : ι → Bool) : List ι → Option ι × ℕ
  | [] => (none, 0)
  | i :: rest =>
    if test i then (some i, 1)
    else let (answer, cost) := scan test rest
         (answer, cost + 1)

theorem scan_spec {ι : Type*} (test : ι → Bool) (ids : List ι) :
    (scan test ids).1 = ids.find? test ∧ (scan test ids).2 ≤ ids.length := by
  induction ids with
  | nil => simp [scan]
  | cons i ids ih =>
    cases ht : test i <;> simp [scan, ht, List.find?, ih.1, ih.2]

/-- Real-distance comparison is the semantic interpretation of the threshold oracle. -/
noncomputable def reference (P : Dataset X n) (q : X) (r : ℝ) :=
  scan (fun i => decide (dist q (P i) ≤ r)) (List.ofFn id)

theorem reference_spec (P : Dataset X n) (q : X) (r : ℝ) :
    (∀ i, (reference P q r).1 = some i → Witness P q r i) ∧
    ((reference P q r).1.isSome ↔ Promised P q r) ∧ (reference P q r).2 ≤ n := by
  let test := fun i => decide (dist q (P i) ≤ r)
  have h := scan_spec test (List.ofFn (id : Fin n → Fin n))
  change (∀ i, (scan test _).1 = some i → _) ∧ ((scan test _).1.isSome ↔ _) ∧ _
  rw [h.1]
  refine ⟨fun i hi => ?_, ?_, by simpa using h.2⟩
  · simpa [test, Witness] using List.find?_some hi
  · simp [Promised, Witness, List.mem_ofFn, test]

noncomputable def referenceScheme (r : ℝ) : Scheme X (Dataset X n) n where
  build P := PMF.pure P
  query idx q := (reference idx q r).1

theorem reference_correct {r : ℝ} (hr : 0 < r) :
    Correct (referenceScheme (X := X) (n := n) r) r 1 1 := by
  classical
  refine ⟨hr, le_rfl, ?_, ?_⟩
  · intro P q idx hidx i hi
    have heq : idx = P := (PMF.mem_support_pure_iff _ _).mp hidx
    subst idx
    simpa using (reference_spec P q r).1 i hi
  · intro P q hq
    have hs := (reference_spec P q r).2.1.mpr hq
    simp [referenceScheme, hs]

theorem query_outside_dataset :
    let P : Dataset ℝ 1 := fun _ => 0
    (∀ i, P i ≠ 1) ∧ (reference P 1 1).1.isSome := by
  dsimp only
  refine ⟨fun _ => zero_ne_one, (reference_spec _ _ _).2.1.mpr ⟨0, ?_⟩⟩
  norm_num [Witness, Real.dist_eq]

end GeneralNormANN
