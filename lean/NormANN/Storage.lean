import NormANN.Random
namespace NormANN
open WordRam
noncomputable section

def unpack (a : Fin 4 → Word w) : ℤ :=
  let m : ℕ := (a 1).toNat + 2^w*((a 2).toNat + 2^w*(a 3).toNat)
  if (a 0).toNat = 0 then (m:ℤ) else -(m:ℤ)

theorem unpack_correct (hw : 0 < w) (hz : |z| ≤ (2:ℤ)^(2*w)) : unpack (encoded w z) = z := by
  have ha : z.natAbs ≤ (2:ℕ)^(2*w) := by
    have he : (z.natAbs:ℤ) ≤ (2:ℤ)^(2*w) := by simpa using hz
    exact_mod_cast he
  have hm : 1 < (2:ℕ)^w := one_lt_pow₀ (by decide) hw.ne'
  have hq : z.natAbs / 2^(w*2) < 2^w := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    rw [Nat.mul_comm w 2]
    exact ha.trans_lt (lt_mul_of_one_lt_left (by positivity) hm)
  have h1 := Nat.mod_add_div z.natAbs (2^w)
  have h2 := Nat.mod_add_div (z.natAbs / 2^w) (2^w)
  rw [Nat.div_div_eq_div_mul,← pow_two,← pow_mul] at h2
  simp only [unpack,encoded,show (0 : Fin 4).val = 0 from rfl,show (1 : Fin 4).val = 1 from rfl,
    show (2 : Fin 4).val = 2 from rfl,show (3 : Fin 4).val = 3 from rfl]
  norm_num only [Nat.mul_zero,Nat.mul_one,pow_zero,Nat.div_one]
  simp only [↓reduceIte,word_toNat,modulus]
  rw [Nat.mod_eq_of_lt hq,h2,h1]
  by_cases h : z < 0
  · simp [h,Nat.mod_eq_of_lt hm,abs_of_neg h]
  · simp [h,not_lt.mp h]

def readPoint (mem : DataMemory w) (b : ℕ) : Tuple d :=
  fun i => unpack (fun j => mem (word w (b+4*i.val+j.val)))

theorem point_eq {mem : DataMemory w} {z : Tuple d}
    (hm : containsPoint mem b z) (hw : 0 < w) (hz : InBox (2*B) z) (hB : B ≤ w) :
    readPoint mem b = z := by
  funext i
  unfold readPoint
  rw [funext (hm i)]
  exact unpack_correct hw ((hz i).trans (pow_le_pow_right₀ (by norm_num) (by omega)))

def Stores (mem : DataMemory w) (b : ℕ) (xs : List (Word w)) :=
  ∀ i : Fin xs.length, mem (word w (b+i.val)) = xs.get i

namespace Stores
variable {mem : DataMemory w} {b : ℕ} {xs ys : List (Word w)}

theorem head {x : Word w} (h : Stores mem b (x::xs)) : mem (word w b) = x :=
  h ⟨0,by simp⟩

theorem tail {x : Word w} (h : Stores mem b (x::xs)) : Stores mem (b+1) xs := by
  intro i
  have hh := h ⟨i.val+1,by simp⟩
  simpa [add_assoc,add_comm 1 i.val] using hh

theorem left (h : Stores mem b (xs++ys)) : Stores mem b xs := by
  intro i
  simpa [List.get_eq_getElem,List.getElem_append_left i.isLt] using h ⟨i.val,by simp; omega⟩

theorem right (h : Stores mem b (xs++ys)) : Stores mem (b+xs.length) ys := by
  intro i
  simpa [List.get_eq_getElem,List.getElem_append_right,add_assoc] using
    h ⟨xs.length+i.val,by simp⟩

theorem frame {out : DataMemory w} (h : Stores mem b xs) (le : b+xs.length ≤ t)
    (eq : ∀ a : Addr w, a.toNat < t → out a = mem a) : Stores out b xs := by
  intro i
  rw [eq (word w (b+i.val)) ((Nat.mod_le _ _).trans_lt (by omega) : (word w (b+i.val)).toNat < t)]
  exact h i

end Stores

def Codec.encode (c : Codec w A m) (x : A) : List (Word w) :=
  List.ofFn (c.split.symm (x, Classical.choice c.inhabited))

@[simp] theorem Codec.encode_length (c : Codec w A m) (x : A) : (c.encode x).length = m :=
  List.length_ofFn

theorem Codec.replay (c : Codec w A m) (x : A) {mem : DataMemory w}
    (h : Stores mem b (c.encode x)) : c.get mem b = x := by
  have he : (fun i : Fin m => mem (word w (b+i.val))) = c.split.symm (x,Classical.choice c.inhabited) := by
    funext i
    simpa [encode,List.get_eq_getElem] using h ⟨i.val,by simp⟩
  unfold get read raw
  rw [he,Equiv.apply_symm_apply]

end
end NormANN
