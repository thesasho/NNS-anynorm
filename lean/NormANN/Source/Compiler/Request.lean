import NormANN.Spec
import NormANN.Source.Compiler.External
import RamLang.Compiler.Proofs.Effects

namespace NormANN.Source.Port
open WordRam RamLang

/-- Fixed inputs for one run, including the reservation used by all its calls. -/
structure Env (d w : Nat) where
  oracle : Tuple d → ℤ
  ρ : RandomMemory w
  bits : Nat
  words : Nat
  stack : Region
  fit : words ≤ modulus w

def args (d : Nat) (mem : DataMemory w) (ptr : Word w) : Tuple d :=
  fun i => (mem (ptr + word w i.val)).toInt

def reply (e : Env d w) (mem : DataMemory w) (ptr : Word w) : Word w :=
  BitVec.ofInt w (e.oracle (args d mem ptr))

structure Valid (e : Env d w) (mem : DataMemory w) (ptr : Word w) : Prop where
  bounds : ptr.toNat + d ≤ e.words
  separate : ∀ i : Fin d, ¬ e.stack.Contains (ptr + word w i.val)
  box : InBox e.bits (args d mem ptr)
  exactReply : (reply e mem ptr).toInt = e.oracle (args d mem ptr)

variable {e : Env d w} {mem : DataMemory w} {ptr : Word w}

theorem Valid.no_wrap (h : Valid e mem ptr) (i : Fin d) :
    (ptr + word w i.val).toNat = ptr.toNat + i.val := by
  have hb := h.bounds
  have hf := e.fit
  rw [add_toNat,word_toNat_of_lt (by omega : i.val < modulus w),Nat.mod_eq_of_lt (by omega)]

theorem outside (bad : e.words < ptr.toNat + d) : ¬ Valid e mem ptr :=
  fun h => Nat.not_le_of_lt bad h.bounds

theorem overlaps (i : Fin d) (bad : e.stack.Contains (ptr + word w i.val)) :
    ¬ Valid e mem ptr := fun h => h.separate i bad

/-- The physical argument agrees pointwise despite arbitrary saved frames. -/
theorem Valid.physical (h : Valid e mem ptr) {s : Machine w}
    (hp : s.regs 0 = ptr) (hm : Compiler.ApplicationMemory e.stack mem s.mem) :
    buffer s d = args d mem ptr := by
  funext i
  simp only [buffer,args,hp,hm _ (h.separate i)]

theorem Valid.portOK (h : Valid e mem ptr) {s : Machine w}
    (hp : s.regs 0 = ptr) (hm : Compiler.ApplicationMemory e.stack mem s.mem) :
    PortOK e.bits e.oracle s e.words := by
  rw [PortOK,h.physical hp hm,hp]
  exact ⟨h.bounds,h.box,h.exactReply⟩

/-- An observable request records the integer reply before conversion back to a word. -/
structure Request (d w : Nat) where
  address : Word w
  argument : Tuple d
  answer : ℤ

def request (e : Env d w) (mem : DataMemory w) (ptr : Word w) : Request d w :=
  ⟨ptr, args d mem ptr, e.oracle (args d mem ptr)⟩

inductive Event (d w : Nat) where
  | access (a : Access w)
  | norm (r : Request d w)

abbrev Log (d w : Nat) := List (Event d w)

def accesses (xs : Log d w) := xs.filterMap fun
  | .access a => some a
  | .norm _ => none

def requests (xs : Log d w) := xs.filterMap fun
  | .access _ => none
  | .norm r => some r

def ordinary (d : Nat) (xs : List (Access w)) : Log d w := xs.map Event.access

@[simp] theorem accesses_ordinary (xs : List (Access w)) :
    accesses (ordinary d xs) = xs := by
  induction xs <;> simp_all [accesses,ordinary]

@[simp] theorem requests_ordinary (xs : List (Access w)) :
    requests (ordinary d xs) = [] := by
  induction xs <;> simp_all [requests,ordinary]

@[simp] theorem requests_append (xs ys : Log d w) :
    requests (xs ++ ys) = requests xs ++ requests ys := List.filterMap_append

@[simp] theorem accesses_append (xs ys : Log d w) :
    accesses (xs ++ ys) = accesses xs ++ accesses ys := List.filterMap_append

end NormANN.Source.Port
