import WordRam.Memory

/-! Natural address intervals and array assertions, independent of algorithms. -/
namespace WordRam

structure Region where
  base : Nat
  size : Nat
  deriving DecidableEq, Repr

def Region.Fits (r : Region) (w : Nat) : Prop := r.base + r.size < modulus w

def Region.Contains (r : Region) (a : Addr w) : Prop :=
  r.base ≤ a.toNat ∧ a.toNat < r.base + r.size

def ArrayAt (mem : DataMemory w) (base : Nat) (xs : List (Word w)) : Prop :=
  ∀ i : Fin xs.length, mem (word w (base + i.val)) = xs[i]

variable {w : Nat} {r s : Region} {i base : Nat} {a : Addr w}
  {mem mem' : DataMemory w} {xs : List (Word w)} {x v : Word w}

theorem Region.index_lt (h : r.Fits w) (hi : i ≤ r.size) :
    r.base + i < modulus w := by
  unfold Fits at h
  omega

theorem Region.contains_index (h : r.Fits w) (hi : i < r.size) :
    r.Contains (word w (r.base + i)) := by
  unfold Contains
  rw [word_toNat_of_lt (Region.index_lt h (Nat.le_of_lt hi))]
  omega

@[simp] theorem arrayAt_nil (mem : DataMemory w) (base : Nat) : ArrayAt mem base [] := by
  intro i
  exact Fin.elim0 i

theorem arrayAt_cons : ArrayAt mem base (x :: xs) ↔
    mem (word w base) = x ∧ ArrayAt mem (base + 1) xs := by
  constructor
  · intro h
    constructor
    · simpa using h ⟨0, by simp⟩
    · intro i
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        h ⟨i.val + 1, by simp⟩
  · rintro ⟨hx, hs⟩ ⟨i, hi⟩
    cases i with
    | zero => simpa using hx
    | succ i =>
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        hs ⟨i, by simpa using hi⟩

theorem ArrayAt.update_outside (h : ArrayAt mem base xs)
    (hf : (Region.mk base xs.length).Fits w)
    (ha : ¬ (Region.mk base xs.length).Contains a) :
    ArrayAt (update mem a v) base xs := by
  intro i
  rw [update_other]
  · exact h i
  · intro he
    exact ha (he ▸ Region.contains_index hf i.isLt)

theorem word_eq_iff_of_lt {a b : Nat} (ha : a < modulus w) (hb : b < modulus w) :
    word w a = word w b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simpa [word_toNat_of_lt ha, word_toNat_of_lt hb] using this
  · rintro rfl
    rfl

theorem arrayAt_append (mem : DataMemory w) (base : Nat) (xs ys : List (Word w)) :
    ArrayAt mem base (xs++ys) ↔ ArrayAt mem base xs ∧ ArrayAt mem (base+xs.length) ys := by
  induction xs generalizing base with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, arrayAt_cons, ih, List.length_cons, and_assoc]
    have he : base + 1 + xs.length = base + (xs.length+1) := by omega
    rw [he]

theorem ArrayAt.push (h : ArrayAt mem base xs) (hf : base+xs.length+1 < modulus w) :
    ArrayAt (update mem (word w (base+xs.length)) v) base (xs++[v]) := by
  rw [arrayAt_append]
  constructor
  · apply h.update_outside (by unfold Region.Fits; simp only; omega)
    unfold Region.Contains
    rw [word_toNat_of_lt (by omega : base+xs.length < modulus w)]
    simp
  · rw [arrayAt_cons]
    exact ⟨update_same _ _ _, by simp⟩

theorem word_add (a b : Nat) : word w a + word w b = word w (a+b) :=
  BitVec.ofNat_add_ofNat a b

theorem word_mul (a b : Nat) : word w a * word w b = word w (a*b) :=
  BitVec.ofNat_mul_ofNat a b

theorem word_sub (a b : Nat) (hb : b < modulus w) (hba : b ≤ a) :
    word w a - word w b = word w (a-b) :=
  BitVec.ofNat_sub_ofNat_of_le a b hb hba

end WordRam
