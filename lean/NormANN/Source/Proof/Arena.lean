import NormANN.Source.Proof.Decode
import NormANN.Source.Proof.Division
import NormANN.WordDistance

namespace NormANN.Source
open WordRam RamLang Port Arithmetic

/-- The part of application RAM below the first frame, for either phase. -/
structure Arena (c : Context d w) (p : Nat) : Prop where
  fit : p+256 ≤ modulus w
  words : p+256 ≤ c.l.words
  stack : p+256 ≤ c.e.stack.base
  protect : c.k+4*d ≤ p
  high : p+256 ≤ c.e.words
  dim : 0 < d

variable {c : Context d w} {p x n : Nat} {m t z : DataMemory w}

theorem Arena.width (h : Arena c p) : 5 < modulus w := by have := h.fit; omega
theorem Arena.dimFit (h : Arena c p) : d < modulus w := by
  have := h.fit
  have := h.protect
  omega

theorem Arena.read (h : Arena c p) (hx : x < p+256) : Readable c (word w x) := by
  have := h.fit
  have := h.words
  have := h.stack
  unfold Readable Region.Contains
  rw [word_toNat_of_lt (by omega)]
  omega

theorem Arena.write (h : Arena c p) (hl : c.k ≤ x) (hx : x < p+256) :
    Writable c (word w x) := by
  have := h.fit
  exact ⟨h.read hx,by rw [word_toNat_of_lt (by omega)]; omega⟩

theorem Arena.slice (h : Arena c p) (hx : x+n ≤ p+256) : Slice c x n :=
  ⟨hx.trans h.fit,fun i hi => h.read (by omega)⟩

theorem Arena.out (h : Arena c p) (x : Nat) (hx : x ≤ 251) : Output c (p+x) :=
  ⟨h.slice (by omega),by have := h.protect; omega⟩

/-- A preservation statement with a caller-selected set of live addresses. -/
def Keeps (m t : DataMemory w) (live : Nat → Prop) :=
  ∀ i, i < modulus w → live i → t (word w i) = m (word w i)

variable {P Q : Nat → Prop}
theorem Keeps.refl (m : DataMemory w) : Keeps m m P := fun _ _ _ => rfl
theorem Keeps.trans (h : Keeps m t P) (g : Keeps t z P) : Keeps m z P :=
  fun i hi hp => (g i hi hp).trans (h i hi hp)
theorem Keeps.mono (h : Keeps m t P) (g : ∀ i, Q i → P i) : Keeps m t Q :=
  fun i hi hq => h i hi (g i hq)
theorem Keeps.save (h : Keeps m t P) (ho : Output c x) {a : Wide.Digits w}
    (sep : ∀ i, P i → i < x ∨ x+5 ≤ i) : Keeps m (Arithmetic.save x a t) P := by
  intro i hi hp
  rw [save_frame ho _ (by rw [word_toNat_of_lt hi]; exact sep i hp),h i hi hp]
theorem Keeps.store (h : Keeps m t P) (hx : x < modulus w) {a : Word w}
    (sep : ∀ i, P i → i ≠ x) : Keeps m (update t (word w x) a) P := by
  intro i hi hp
  rw [update_other _ _ _ _ ((word_eq_iff_of_lt hi hx).not.mpr (sep i hp)),h i hi hp]
theorem Keeps.view (h : Keeps m t P) {a : Wide.Digits w} (v : View c m x a)
    (sep : ∀ i, x ≤ i → i < x+5 → P i) : View c t x a := by
  have := v.fit
  exact ⟨v.toSlice,fun i => (h _ (by omega) (sep _ (by omega) (by omega))).trans (v.get i)⟩

theorem lt_word {i : Nat} (hn : n < modulus w) (hi : i < n) :
    Comparison.test .lt (word w i) (word w n) = true := by
  simp only [Comparison.test,word_toNat_of_lt hn,word_toNat_of_lt (hi.trans hn),
    decide_eq_true hi]

theorem end_word (w n : Nat) : Comparison.test .lt (word w n) (word w n) = false := by
  simp [Comparison.test]

theorem Port.Run.norm {free : Nat} {l u : Locals w} {a : Atom} {ptr v : Word w}
    (id : c.p.id = 1) (ha : a.eval l = .ok ptr) (room : 3 ≤ free)
    (hv : Valid c.e m ptr) (he : reply c.e m ptr = v) (assign : writeLocal l dst v = .ok u) :
    Run c free (.call dst 1 [a]) l m (.next u) m
      ((Compiler.arguments 0 [a]).length+10+normBodyWork) 3 1 := by
  subst v
  nth_rw 1 [←id]
  exact ⟨_,_,_,.norm ha room hv assign,by simp [Safe,accesses,Compiler.Separated],le_rfl,le_rfl,rfl⟩

theorem Arena.port (h : Arena c p) (bits : c.e.bits = b)
    {v : Fin d → Word w} (ok : Wide.ValidCall c.e.oracle b v)
    (mem : ∀ i : Fin d, m (word w (p-d+i.val)) = v i) :
    Valid c.e m (word w (p-d)) ∧ reply c.e m (word w (p-d)) = Wide.port c.e.oracle v := by
  have eq : Port.args d m (word w (p-d)) = fun i => (v i).toInt := by
    funext i
    rw [Port.args,word_add,mem]
  have := h.fit
  have := h.high
  have := h.protect
  unfold Port.reply
  rw [eq]
  refine ⟨⟨by rw [word_toNat_of_lt (by omega)]; omega,fun i => ?_,?_,?_⟩,rfl⟩
  · rw [word_add]
    exact (h.read (by omega)).2
  · rw [bits,eq]; exact ok.1
  · rw [Port.reply,eq]; exact ok.2

macro "invoke_fn" lookup:term " from_lib " lib:term " with_frame " size:num " using " body:term : tactic =>
  `(tactic| run_call $lookup with_id (by rw [($lib).id]; decide)
    with_room (by change $size ≤ _; omega) using $body)

end NormANN.Source
