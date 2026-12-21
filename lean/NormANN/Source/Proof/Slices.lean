import NormANN.WordGrid
import NormANN.Source.Compiler.RunSteps
import NormANN.Source.Proof.Counters
import NormANN.Source.Proof.Carry
import NormANN.Source.Algorithm.Arithmetic

namespace NormANN.Source.Arithmetic
open WordRam RamLang Port Wide

def linear := Algorithm.arithmetic.functions[6]'(by decide)
def splitFn := Algorithm.arithmetic.functions[7]'(by decide)
def inputFn := Algorithm.arithmetic.functions[8]'(by decide)
def unitFn := Algorithm.arithmetic.functions[9]'(by decide)
def ge := Algorithm.arithmetic.functions[10]'(by decide)
def absFn := Algorithm.arithmetic.functions[11]'(by decide)
def maxFn := Algorithm.arithmetic.functions[12]'(by decide)
def divFn := Algorithm.arithmetic.functions[13]'(by decide)

structure Library (p : Port.Program) : Prop extends Sizing.Library p where
  carry : p.table.functions[0]? = some Carry.helper
  linear : p.table.functions[6]? = some Arithmetic.linear
  splitFn : p.table.functions[7]? = some Arithmetic.splitFn
  inputFn : p.table.functions[8]? = some Arithmetic.inputFn
  unitFn : p.table.functions[9]? = some Arithmetic.unitFn
  ge : p.table.functions[10]? = some Arithmetic.ge
  absFn : p.table.functions[11]? = some Arithmetic.absFn
  maxFn : p.table.functions[12]? = some Arithmetic.maxFn
  divFn : p.table.functions[13]? = some Arithmetic.divFn

/-- A contiguous slice has no wrapped addresses and no stack overlap. -/
structure Slice (c : Context d w) (x n : Nat) : Prop where
  fit : x+n ≤ modulus w
  read : ∀ i, i < n → Readable c (word w (x+i))

structure Output (c : Context d w) (o : Nat) : Prop extends Slice c o 5 where
  low : c.k ≤ o

structure View (c : Context d w) (m : DataMemory w) (x : Nat) (a : Digits w) : Prop
    extends Slice c x 5 where
  get : ∀ i : Fin 5, m (word w (x+i.val)) = a i

def Compatible (o x : Nat) := o = x ∨ o+5 ≤ x ∨ x+5 ≤ o

/-- The write order agrees with the increasing digit loop. -/
def put (o : Nat) (a : Digits w) (m : DataMemory w) : Nat → DataMemory w
  | 0 => m
  | i+1 => update (put o a m i) (word w (o+i)) (a ⟨i%5,by omega⟩)

def save (o : Nat) (a : Digits w) (m : DataMemory w) := put o a m 5

variable {c : Context d w} {m : DataMemory w} {x o i : Nat} {a b : Digits w}

theorem Output.write (h : Output c o) (i : Nat) (hi : i < 5) : Writable c (word w (o+i)) := by
  have := h.fit
  exact ⟨h.read i hi,by rw [word_toNat_of_lt (by omega)]; exact h.low.trans (Nat.le_add_right ..)⟩

theorem put_frame (fit : o+i ≤ modulus w) (addr : Addr w)
    (outside : addr.toNat < o ∨ o+i ≤ addr.toNat) : put o a m i addr = m addr := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [put,update_other _ _ _ _ (by
      intro he
      rw [he,word_toNat_of_lt (by omega)] at outside
      omega)]
    exact ih (by omega) (by omega)

theorem put_read (fit : o+i ≤ modulus w) (hi : i ≤ 5) (j : Fin 5) (hj : j.val < i) :
    put o a m i (word w (o+j.val)) = a j := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [put]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | eq
    · rw [update_other _ _ _ _ ((word_eq_iff_of_lt (by omega) (by omega)).not.mpr (by omega))]
      exact ih (by omega) (by omega) lt
    · rw [eq,update_same]
      exact congrArg a (Fin.ext (by simp only [Nat.mod_eq_of_lt (by omega : i < 5)]; omega))

theorem saved (h : Output c o) : View c (save o a m) o a :=
  ⟨h.toSlice,fun j => put_read h.fit le_rfl j j.isLt⟩

theorem save_frame (h : Output c o) (addr : Addr w) (outside : addr.toNat < o ∨ o+5 ≤ addr.toNat) :
    save o a m addr = m addr := put_frame h.fit addr outside

theorem View.after (hx : View c m x a) (ho : Output c o) (sep : o+5 ≤ x ∨ x+5 ≤ o) :
    View c (save o b m) x a := by
  refine ⟨hx.toSlice,fun j => ?_⟩
  have := hx.fit
  rw [save_frame ho _ (by rw [word_toNat_of_lt (by omega)]; omega)]
  exact hx.get j

theorem View.unread (hx : View c m x a) (ho : Output c o) (aliasOK : Compatible o x)
    (j : Fin 5) : put o b m j.val (word w (x+j.val)) = a j := by
  have := hx.fit
  have := ho.fit
  unfold Compatible at aliasOK
  rw [put_frame (by omega) _ (by rw [word_toNat_of_lt (by omega)]; omega)]
  exact hx.get j

end NormANN.Source.Arithmetic
