import NormANN.Children
namespace NormANN.Asm
open WordRam Exp
set_option maxRecDepth 4096

def arena (n d k : ℕ) := retained n d k+18*n

structure Builder (c : Context d w) (m : Store w) (S : Setup d) (N : John d)
    (P : Fin n → Tuple d) : Prop extends Kernel c m S N P (arena n d S.k) where
  openData : c.protectedWords = 0
  random : c.l.random = randomWords n d S.k
  fitR : c.l.random < modulus w
  fitN : 4096*n < modulus w
  count : m.loc 0 = word w n
  trials : m.loc 10 = word w (trialCap S.k)
  trialsFit : trialCap S.k < modulus w
  levelsN : m.loc 8 = word w (height n)

structure Segment (n d k src dst len : ℕ) : Prop where
  low : retained n d k ≤ src
  low' : retained n d k ≤ dst
  end1 : src+len ≤ arena n d k
  end2 : dst+len ≤ arena n d k
  sep : src+len ≤ dst ∨ dst+len ≤ src

variable {m t : Store w} {c : Context d w} {S : Setup d} {N : John d} {P : Fin n → Tuple d}
    {A : ℕ → Prop} {X : Group n}

theorem Builder.end_fit (h : Builder c m S N P) : arena n d S.k < modulus w := h.toKernel.in_range

theorem Builder.top (h : Builder c m S N P) : arena n d S.k ≤ c.top := by
  have := h.ready.hi; omega

theorem Builder.frame (h : Builder c m S N P) (g : Writes m t k (arena n d S.k) A)
    (hk : 15 ≤ k) (hp : ∀ i, i < 4*d*n → ¬ A i) : Builder c t S N P := by
  have hh := g.front ((Nat.le_add_right _ _).trans h.reserve) hp
  refine ⟨?_,h.openData,h.random,h.fitR,h.fitN,(g.loc 0 (by change 0 < k; omega)).trans h.count,
    (g.loc 10 (by change 10 < k; omega)).trans h.trials,h.trialsFit,
    (g.loc 8 (by change 8 < k; omega)).trans h.levelsN⟩
  have ht := h.toKernel
  exact ⟨h.ready.frame hh hk,h.valid,h.cap,h.oracle,(g.loc 3 (by change 3 < k; omega)).trans h.exp,
    (g.loc 13 (by change 13 < k; omega)).trans h.radius,h.bw,h.box,
    fun i => (h.data i).frame hh (by
      have h := Nat.mul_le_mul_left (4*d) i.isLt; rwa [Nat.mul_succ] at h), h.lo,
    (g.loc 5 (by change 5 < k; omega)).trans h.keep,h.reserve,
    (g.loc 6 (by change 6 < k; omega)).trans h.level,
    (g.loc 11 (by change 11 < k; omega)).trans h.size,h.fit⟩

theorem Builder.front (h : Builder c m S N P) (g : Front m t k (arena n d S.k)) (hk : 15 ≤ k) :
    Builder c t S N P := h.frame (g.writes (fun _ => False)) hk (fun _ _ => id)

theorem Builder.ids_fit (h : Builder c m S N P) (X : Group n) : 4096*X.card < modulus w :=
  (Nat.mul_le_mul_left _ (show X.card ≤ n by simpa using Finset.card_le_univ X)).trans_lt h.fitN

theorem Builder.check_bound (h : Builder c m S N P) :
    measureTime d (digits d S.k) + 1 ≤ paintTime d (digits d S.k) :=
  (numerical_time h.valid.hd h.valid.hk).2.1

structure Task (c : Context d w) (m : Store w) (S : Setup d) (N : John d) (P : Fin n → Tuple d)
    (X : Group n) (a src dst : ℕ) : Prop extends Builder c m S N P where
  lower : 4*d*n ≤ a
  upper : a+stride d S.k ≤ retained n d S.k
  seg : Segment n d S.k src dst X.card
  idsAt : Packed m src (ids X)
  root : m.loc 17 = word w a
  first : m.loc 20 = word w src
  second : m.loc 21 = word w dst
  length : m.loc 22 = word w X.card

def trialRegion (d k a dst sz i : ℕ) :=
  span (a+3) (sampleWords d k) i ∨ span dst sz i

theorem Task.frame (h : Task c m S N P X a src dst)
    (g : Writes m t k (arena n d S.k) (trialRegion d S.k a dst X.card))
    (hk : 23 ≤ k) : Task c t S N P X a src dst := by
  have hlo := h.lower
  have hhi := h.upper
  unfold stride at hhi
  obtain ⟨hl,hl',he,_,hd⟩ := h.seg
  refine ⟨h.toBuilder.frame g (by omega) (by unfold trialRegion span; intros; omega),hlo,h.upper,h.seg,
    h.idsAt.frame ?_,(g.loc _ (by change 17 < k; omega)).trans h.root,
    (g.loc _ (by change 20 < k; omega)).trans h.first,(g.loc _ (by change 21 < k; omega)).trans h.second,
    (g.loc _ (by change 22 < k; omega)).trans h.length⟩
  intro i hi hj; rw [ids_length] at hj; exact g.data _ (by omega) (by unfold trialRegion span; omega)

theorem Task.front (h : Task c m S N P X a src dst)
    (g : Front m t k (arena n d S.k)) (hk : 23 ≤ k) : Task c t S N P X a src dst :=
  h.frame (g.writes _) hk

end NormANN.Asm
