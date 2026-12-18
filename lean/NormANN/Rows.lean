import NormANN.QueryCode
namespace NormANN.Asm
open WordRam Exp
open scoped Classical
set_option maxRecDepth 4096

def ids (X : Group n) := X.sort (· ≤ ·)
@[simp] theorem ids_length (X : Group n) : (ids X).length = X.card := Finset.length_sort ..
theorem ids_univ (n : ℕ) : ids (Finset.univ : Group n) = List.finRange n := by
  unfold ids
  rw [← List.toFinset_finRange n,List.toFinset_sort _ (List.nodup_finRange n)]
  exact (List.pairwise_lt_finRange n).imp le_of_lt

theorem ids_filter (X : Group n) (p : Fin n → Bool) :
    (ids X).filter p = ids (X.filter (fun i => p i)) := by
  unfold ids
  have h := (List.toFinset_sort (· ≤ ·) ((Finset.sort_nodup (· ≤ ·) X).filter p)).mpr
    ((Finset.sort_sorted _ X).filter p)
  rw [List.toFinset_filter,Finset.sort_toFinset] at h
  exact h.symm

def Packed (m : Store w) (a : ℕ) (xs : List (Fin n)) :=
  ∀ (i : ℕ) (hi : i < xs.length), m.data (a+i) = word w xs[i].val

variable {m s t : Store w} {X : Group n} {xs : List (Fin n)} {i : Fin n}

theorem Packed.frame (h : Packed m a xs)
    (g : ∀ j, a ≤ j → j < a+xs.length → t.data j = m.data j) : Packed t a xs :=
  fun i hi => (g _ (by omega) (by omega)).trans (h i hi)

theorem Packed.head (h : Packed m a (i::xs)) : m.data a = word w i.val := h 0 (by simp)

theorem Packed.tail (h : Packed m a (i::xs)) : Packed m (a+1) xs := by
  intro j hj
  rw [show a+1+j = a+(j+1) by omega]
  exact h (j+1) (by simp [hj])

theorem Packed.cons (h : Packed m (a+1) xs) (hi : m.data a = word w i.val) : Packed m a (i::xs) := by
  rintro (_|j) hj
  · exact hi
  · simp at hj
    rw [show a+j.succ=a+1+j by omega]
    exact h j hj

theorem Packed.get (h : Packed m a (ids X)) (i : Fin X.card) :
    m.data (a+i.val) = word w (X.orderIsoOfFin rfl i).val.val := by
  rw [Finset.coe_orderIsoOfFin_apply,Finset.orderEmbOfFin_apply]
  exact h _ (by rw [ids_length]; exact i.isLt)

theorem Packed.min (h : Packed m a (ids X)) (hx : X.Nonempty) :
    m.data a = word w (X.min' hx).val := by
  have ht := h.get ⟨0,hx.card_pos⟩
  rw [Finset.coe_orderIsoOfFin_apply,Finset.orderEmbOfFin_zero] at ht; exact ht

def span (a r j : ℕ) := a ≤ j ∧ j < a+r

/-- Only the indicated addresses may change below the evaluator scratch. -/
structure Writes (m t : Store w) (k b : ℕ) (region : ℕ → Prop) : Prop where
  loc : ∀ i : Slot, i.val < k → t.loc i = m.loc i
  data : ∀ i, i < b → ¬region i → t.data i = m.data i

variable {A B C : ℕ → Prop}
theorem Front.writes (h : Front m s n b) (A : ℕ → Prop) : Writes m s n b A :=
  ⟨h.loc,fun _ hi _ => h.data _ hi⟩

theorem Writes.mono (h : Writes m s n b A) (hk : k ≤ n) (ha : ∀ i, A i → B i) :
    Writes m s k b B :=
  ⟨fun i hi => h.loc i (by omega),fun i hi hg => h.data i hi (mt (ha i) hg)⟩

theorem Writes.trans (h : Writes m s n b A) (g : Writes s t k b A) (hk : n ≤ k) :
    Writes m t n b A :=
  ⟨fun i hi => (g.loc i (by omega)).trans (h.loc i hi),fun i hi hg =>
    (g.data i hi hg).trans (h.data i hi hg)⟩

theorem Writes.thenFront (h : Writes m s n b A) (g : Front s t k b) (hk : n ≤ k) :
    Writes m t n b A := h.trans (g.writes A) hk

theorem Writes.save (h : Writes m s n b A) (j : Slot) (v : Word w) (hj : n ≤ j.val) :
    Writes m (s.set j v) n b A := h.thenFront ((Keep.set s j v hj).front b) le_rfl

theorem Writes.put (h : Writes m s n b A) (j : ℕ) (v : Word w) (hj : A j) :
    Writes m (s.put j v) n b A :=
  ⟨h.loc,fun i hi hg => (update_other s.data j i v (fun e => hg (e.symm ▸ hj))).trans (h.data _ hi hg)⟩

theorem Writes.front (h : Writes m s k b A) (hp : p ≤ b) (ha : ∀ i, i < p → ¬ A i) :
    Front m s k p := ⟨h.loc,fun i hi => h.data i (hi.trans_le hp) (ha i hi)⟩

theorem Patch.writes (h : Patch m t k a r) (b : ℕ) : Writes m t k b (span a r) :=
  ⟨h.loc,fun i _ he => h.data _ (by unfold span at he; omega)⟩

end NormANN.Asm
