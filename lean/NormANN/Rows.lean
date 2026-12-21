import NormANN.Records
namespace NormANN.Asm
open WordRam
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
  have h := (List.toFinset_sort (· ≤ ·) ((Finset.sort_nodup X (· ≤ ·)).filter p)).mpr
    ((Finset.pairwise_sort X (· ≤ ·)).filter p)
  rw [List.toFinset_filter,Finset.sort_toFinset] at h
  exact h.symm

def Packed (m : ℕ → Word w) (a : ℕ) (xs : List (Fin n)) :=
  ∀ (i : ℕ) (hi : i < xs.length), m (a+i) = word w xs[i].val

variable {m t : ℕ → Word w} {X : Group n} {xs : List (Fin n)} {i : Fin n}

theorem Packed.frame (h : Packed m a xs)
    (g : ∀ j, a ≤ j → j < a+xs.length → t j = m j) : Packed t a xs :=
  fun i hi => (g _ (by omega) (by omega)).trans (h i hi)

theorem Packed.head (h : Packed m a (i::xs)) : m a = word w i.val := h 0 (by simp)

theorem Packed.tail (h : Packed m a (i::xs)) : Packed m (a+1) xs := by
  intro j hj
  rw [show a+1+j = a+(j+1) by omega]
  exact h (j+1) (by simp [hj])

theorem Packed.cons (h : Packed m (a+1) xs) (hi : m a = word w i.val) : Packed m a (i::xs) := by
  rintro (_|j) hj
  · exact hi
  · simp at hj
    rw [show a+j.succ=a+1+j by omega]
    exact h j hj

theorem Packed.get (h : Packed m a (ids X)) (i : Fin X.card) :
    m (a+i.val) = word w (X.orderIsoOfFin rfl i).val.val := by
  rw [Finset.coe_orderIsoOfFin_apply,Finset.orderEmbOfFin_apply]
  exact h _ (by rw [ids_length]; exact i.isLt)

theorem Packed.min (h : Packed m a (ids X)) (hx : X.Nonempty) :
    m a = word w (X.min' hx).val := by
  have ht := h.get ⟨0,hx.card_pos⟩
  rw [Finset.coe_orderIsoOfFin_apply,Finset.orderEmbOfFin_zero] at ht; exact ht

def span (a r j : ℕ) := a ≤ j ∧ j < a+r

end NormANN.Asm
