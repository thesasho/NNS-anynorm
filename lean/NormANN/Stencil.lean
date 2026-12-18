import NormANN.ObjectiveCode
namespace NormANN.Asm
open WordRam Exp Wide IntMap
set_option maxRecDepth 4096

structure Layout (c : Context d w) (m : Store w) (b : ℕ) : Prop where
  read : m.loc 71 = word w b
  acc : m.loc 72 = word w (b+d)
  scratch : m.loc 73 = word w (b+2*d)
  lo : c.protectedWords ≤ b

def ValidPoint (w : ℕ) (S : Setup d) (x z : Tuple d) (j : Fin (levels d)) (y : SmallVec w d) :=
  ValidCall S.oracle (32*digits d S.k)
    (args (word w w) (digits d S.k) j.val (normalized w (digits d S.k) x z) (den w S x z) y)

structure ValidStencil (w : ℕ) (S : Setup d) (x z : Tuple d) (j : Fin (levels d))
    (y : SmallVec w d) : Prop where
  center : ValidPoint w S x z j y
  plus : ∀ i, ValidPoint w S x z j (bump y i (word w 16))
  minus : ∀ i, ValidPoint w S x z j (bump y i (-word w 16))

/-- A draw is a contiguous subarray of the retained seed. -/
def DrawAt (m : Store w) (b : ℕ) (ω : (config u).Draw d) :=
  ∀ i, (m.data (b+i.val)).toNat % (config u).P = (ω i).val

variable {m t : Store w} {c : Context d w} {S : Setup d} {N : John d} {x z : Tuple d}
    {j : Fin (levels d)}

theorem Layout.frame (h : Layout c m b) (ht : Front m t n p) (hn : 74 ≤ n) :
    Layout c t b :=
  ⟨(ht.loc _ (by change 71 < n; omega)).trans h.read,
   (ht.loc _ (by change 72 < n; omega)).trans h.acc,
   (ht.loc _ (by change 73 < n; omega)).trans h.scratch,h.lo⟩

theorem Eval.safe (h : Eval c m S N x z p l j)
    {v : Tuple d} (hv : Box 2 (lift (U (digits d S.k)) v))
    (ω : (chosen d S.k).Draw d) :
    ValidStencil w S x z j (perturbWords (word w w) (digits d S.k) (bits w v) ω) := by
  let u := digits d S.k
  let val := normalize S.oracle (32*u) S.B S.R (x-z)
  have hd := domain_of_setup h.valid h.cap (x-z) j
  have hn : Rep u 40 (den w S x z) val.2 :=
    normal_eq h.cap h.valid.ha h.toInputs.dim h.toInputs.rep h.bw
      (radius_bound h.valid.hd h.valid.hk) h.valid.pos
  have hx (i : Fin d) : Rep u 34 (normalized w u x z i) (val.1 i) := by
    rw [normalized,factor_eq h.cap (by decide),powW]
    exact (h.toInputs.rep i).times (Mag.pow2 u 32)
  obtain ⟨hc,hs⟩ := hd.stencil hv ω
  rw [perturb_eq h.cap]
  refine ⟨(hd.objective_eq hx hn hc).1,?_,?_⟩
  · intro i
    rw [show word w 16 = BitVec.ofInt w 16 by rfl,bump_eq]
    exact (hd.objective_eq hx hn (hs i).1).1
  · intro i
    rw [show -word w 16 = BitVec.ofInt w (-16) by rw [BitVec.ofInt_neg]; rfl,bump_eq]
    exact (hd.objective_eq hx hn (hs i).2).1

structure Trial (c : Context d w) (m : Store w) (S : Setup d) (N : John d)
    (x z : Tuple d) (b : ℕ) (j : Fin (levels d)) (v : SmallVec w d)
    (ω : (chosen d S.k).Draw d) : Prop extends Eval c m S N x z (b+3*d) b j, Layout c m b where
  vec : HoldsArray m b v
  draw : ∃ a, m.loc 110 = word w a ∧ a+d ≤ b ∧ DrawAt (u := digits d S.k) m a ω

namespace Trial
variable {v : SmallVec w d} {ω : (chosen d S.k).Draw d} (h : Trial c m S N x z b j v ω)
include h

theorem frame (g : Front m t n q) (hn : 111 ≤ n) (hq : b+d ≤ q) :
    Trial c t S N x z b j v ω := by
  obtain ⟨a,ha,hb,hv⟩ := h.draw
  refine ⟨h.toEval.frame g (by omega) (by omega),h.toLayout.frame g (by omega),h.vec.frame g hq,
    a,(g.loc _ (by change 110 < n; omega)).trans ha,hb,?_⟩
  intro i; rw [g.data _ (by omega)]; exact hv i

theorem shift_read (i : Fin d) (hi : m.loc 230 = word w i.val) :
    shifted.eval m = perturbWords (word w w) (digits d S.k) v ω i := by
  obtain ⟨a,ha,hb,hv⟩ := h.draw
  have hf := h.ready.fit
  have hc := h.cap.bits
  let u := digits d S.k
  have he : Wide.factor (word w w) u 10 = word w ((config u).P) := by
    rw [Wide.factor,power_eq (by unfold u; omega)]
    change word w (2^(10*u)) = word w ((2^u)^10)
    rw [← pow_mul,mul_comm 10]
  have hp : (config u).P < modulus w := by
    change (2^u)^10 < 2^w
    rw [← pow_mul]; exact Nat.pow_lt_pow_right (by decide) (by unfold u; omega)
  have hd : drawWord.eval m = word w (ω i).val := by
    rw [drawWord,mod_eval,get_eval,add_eval,var_eval,var_eval,ha,hi,word_add,
      word_toNat_of_lt (by omega),h.ready.fac,he,unsignedMod,word_toNat_of_lt hp,hv]
  rw [shifted,add_eval,mul_eval,get_eval,add_eval,var_eval,var_eval,h.read,hi,word_add,
    word_toNat_of_lt (by omega),h.vec,h.ready.fac,mul_eval,add_eval,hd]
  rfl

theorem unbumped (he : m.loc 151 = 0) :
    Sampled m (b+3*d) (perturbWords (word w w) (digits d S.k) v ω) := by
  intro i t ht hi
  rw [sample,add_eval,(h.frame ht (by decide) (by omega)).shift_read i hi,
    eval, var_eval _ 151,ht.loc _ (by decide),he]
  split <;> exact BitVec.add_zero _

theorem bumped (i : Fin d) (he : m.loc 150 = word w i.val) (ha : m.loc 151 = a) :
    Sampled m (b+3*d) (bump (perturbWords (word w w) (digits d S.k) v ω) i a) := by
  intro k t ht hk
  have eq : word w k.val = word w i.val ↔ k = i :=
    ⟨fun e => Fin.ext (by
      have ht' := congrArg BitVec.toNat e
      rw [word_toNat_of_lt (k.isLt.trans h.ready.dfit),
        word_toNat_of_lt (i.isLt.trans h.ready.dfit)] at ht'; exact ht'),fun e => by rw [e]⟩
  rw [sample,add_eval,(h.frame ht (by decide) (by omega)).shift_read k hk,
    eval, var_eval _ 151,ht.loc _ (by decide),ha,var_eval _ 150,ht.loc _ (by decide),he,var_eval,hk,
    Comparison.test]
  simp only [beq_iff_eq,eq]
  rfl
end Trial
end NormANN.Asm
