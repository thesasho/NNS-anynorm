import NormANN.Source.Proof.Sizing

namespace NormANN.Source.Sizing
open WordRam RamLang Port

variable {s : Shape} {c i : Nat}

theorem writeFields_frame (xs : List Nat) (m : DataMemory w)
    (fit : c+i+xs.length ≤ modulus w) {a : Addr w}
    (outside : a.toNat < c+i ∨ c+i+xs.length ≤ a.toNat) :
    writeFields (word w c) i xs m a = m a := by
  induction xs generalizing i m with
  | nil => rfl
  | cons x xs ih =>
    rw [writeFields,word_add]
    rw [List.length_cons] at outside fit
    rw [ih _ (by omega) (by omega),update_other]
    intro he
    rw [he,word_toNat_of_lt (by omega)] at outside
    omega

theorem writeFields_read (xs : List Nat) (m : DataMemory w)
    (fit : c+i+xs.length ≤ modulus w) (j : Fin xs.length) :
    writeFields (word w c) i xs m (word w (c+i+j.val)) = word w xs[j] := by
  induction xs generalizing i m with
  | nil => exact Fin.elim0 j
  | cons x xs ih =>
    rw [writeFields,word_add]
    rw [List.length_cons] at fit
    cases j using Fin.cases with
    | zero =>
      change writeFields (word w c) (i+1) xs _ (word w (c+i)) = word w x
      rw [writeFields_frame _ _ (by omega) (.inl (by rw [word_toNat_of_lt (by omega)]; omega)),
        update_same]
    | succ j =>
      change writeFields (word w c) (i+1) xs _ (word w (c+i+(j.val+1))) = word w xs[j]
      rw [show c+i+(j.val+1) = c+(i+1)+j.val by omega]
      exact ih _ (by omega) j

/-- Context representation available after sizing or copying the context. -/
structure Ready (s : Shape) (c : Nat) (m : DataMemory s.w) : Prop extends Inputs s (word s.w c) m where
  derived : ∀ j : Fin (fields s).length, m (word s.w (c+5+j.val)) = word s.w (fields s)[j]

theorem initialized {m : DataMemory s.w} (hi : Inputs s (word s.w c) m)
    (fit : c+14 ≤ modulus s.w) :
    Ready s c (writeFields (word s.w c) 5 (fields s) m) := by
  have hf : c+5+(fields s).length ≤ modulus s.w := by rw [show (fields s).length = 9 from rfl]; omega
  refine ⟨⟨?_,?_,?_,?_,?_⟩,writeFields_read _ _ hf⟩
  · rw [writeFields_frame _ _ hf (.inl (by rw [word_toNat_of_lt (by omega)]; omega)), hi.n]
  all_goals
    rw [writeFields_frame _ _ hf (.inl (by rw [word_add,word_toNat_of_lt (by omega)]; omega))]
    first | exact hi.d | exact hi.k | exact hi.B | exact hi.width

theorem Ready.kept {m : DataMemory s.w} (h : Ready s c m) :
    m (word s.w (c+5)) = word s.w s.keep := h.derived ⟨0,by simp [fields]⟩

variable {e : Port.Env d s.w} {l : Limits} {k : Nat}

theorem safe (low : k ≤ c) (high : c+14 ≤ l.words) (fit : l.words ≤ modulus s.w)
    (sep : c+14 ≤ e.stack.base) :
    Safe e k l (ordinary d (trace s (word s.w c))) := by
  rw [Safe,accesses_ordinary]
  have addr (i : Nat) (hi : i < 14) : (word s.w (c+i)).toNat = c+i :=
    word_toNat_of_lt (by omega)
  have base : (word s.w c).toNat = c := addr 0 (by decide)
  simp (disch := decide) only [trace,stores,fields,word_add,Compiler.Separated,List.forall_mem_append,
    List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,Permitted,
    ABI.applicationEvent,addr,base]
  simp only [Bool.not_eq_true',Bool.and_eq_false_imp,decide_eq_true_eq,decide_eq_false_iff_not]
  grind

end NormANN.Source.Sizing
