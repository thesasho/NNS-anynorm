import NormANN.ParityCode
namespace NormANN.Asm
open WordRam Exp
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

def prepare := (assign 71 (var 14 - 3*var 1)).seq
  ((assign 72 (var 71+var 1)).seq (assign 73 (var 72+var 1)))
def paint := normalization.seq (prepare.seq parity)
def paintTime (d u : ℕ) := (measureTime d u+5)+(3+parityTime d u)
def paintCalls (d u : ℕ) := 1+parityCalls d u

variable {c : Context d w} {m : Store w} {S : Setup d} {N : John d} {x z : Tuple d} {ω : S.Coins}

theorem prepare_run (h : Ready c m u (b+3*d)) (lo : c.protectedWords ≤ b) :
    ∃ t, Run c prepare m t 3 ∧ Keep m t 71 ∧ Layout c t b := by
  let s := m.set 71 (word w b)
  let t := s.set 72 (word w (b+d))
  have hk : Keep m s 71 := Keep.set m 71 _ (by decide)
  have hf : Keep m t 71 := hk.save 72 _ (by decide)
  have h1 := Run.set c m 71 (var 14-3*var 1) (word w b) (by decide) (by
    rw [sub_eval,var_eval,h.base,mul_eval,nat_eval,var_eval,h.dim,word_mul,
      word_sub (b+3*d) (3*d) (by have := h.fit; omega) (by omega),Nat.add_sub_cancel])
  have h2 := Run.set c s 72 (var 71+var 1) (word w (b+d)) (by decide)
    (add_ptr s (Store.here ..) ((hk.loc _ (by decide)).trans h.dim))
  have h3 := Run.set c t 73 (var 72+var 1) (word w (b+2*d)) (by decide) (by
    rw [add_ptr t (show t.loc 72 = word w (b+d) from Store.here ..) ((hf.loc _ (by decide)).trans h.dim),
      show b+d+d=b+2*d by omega])
  have run := h1.seq (h2.seq h3)
  refine ⟨_,run,hf.save 73 _ (by decide),?_,?_,Store.here ..,lo⟩
  · rw [Store.other _ 73 71 _ (by decide)]; unfold t s
    rw [Store.other _ 72 71 _ (by decide),Store.here]
  · rw [Store.other _ 73 72 _ (by decide)]; exact Store.here ..

theorem paint_run (h : Inputs c m S N x z (b+3*d) b)
    (lo : c.protectedWords ≤ b) (hs : Seeded m S b ω) (hl : m.loc 6 = word w (levels d))
    (fit : levels d < modulus w) :
    let u := digits d S.k
    ∃ t, Run c paint m t (paintTime d u) (paintCalls d u) ∧ Front m t 64 b ∧
      (t.loc 64 ≠ 0 ↔ S.paint z ω x) := by
  obtain ⟨s,h1,hk,he⟩ := normalize_run h
  obtain ⟨t,h2,hg,ht⟩ := prepare_run (h.ready.frame hk (by decide)) lo
  have hf := (hk.keep hg (by decide)).mono le_rfl (by omega : b ≤ b+3*d)
  have g : Paint c t S N x z b ω :=
    ⟨h.frame hf (by decide) le_rfl,ht,hs.frame hf (by decide) le_rfl,
      (bank_eq hg (by decide) (by decide)).trans he,(hf.loc _ (by decide)).trans hl⟩
  obtain ⟨v,h3,hv,hh⟩ := parity_run g fit
  have run := h1.seq (h2.seq h3)
  rw [zero_add] at run
  exact ⟨_,run,(hf.mono (by decide : 64 ≤ 65) le_rfl).trans hv le_rfl le_rfl,hh⟩

theorem paint_calls (d k : ℕ) :
    paintCalls d (digits d k) = 1+(2*d+1)*levels d*(chosen d k).T*(chosen d k).retries := by
  change 1+levels d * (rounds (digits d k) * (20*digits d k*(1+d*2))) =
    1+(2*d+1)*levels d*rounds (digits d k)*(20*digits d k)
  ring

theorem numerical_time (hd : 1 ≤ d) (hk : 1 ≤ k) :
    let W := base d k
    let u := digits d k
    paintCalls d u ≤ W^19 ∧ measureTime d u + 1 ≤ paintTime d u ∧
    paintTime d u ≤ W^20 := by
  let W := base d k
  let u := digits d k
  have h := scale_base hd hk
  have hb : 65536 ≤ W := h.big
  have hu : u ≤ W := Nat.lt_two_pow_self.le
  have hd' : d ≤ W := h.dim_le
  have hl : levels d ≤ W := h.lev
  refine ⟨by rw [paint_calls]; exact h.slots,by unfold paintTime; omega,?_⟩
  let poly (D U L T : ℕ) := (measureTime D U+5) + (3+(3+duration L
    (2+(((duration D 1+duration D 1)+(3+iterTime D U T))+((2+duration D 2)+3)))+1))
  change poly d u (levels d) (W^14) ≤ W^20
  have hi : poly d u (levels d) (W^14) ≤ poly W W W (W^14) := by
    unfold poly iterTime advanceTime retryTime tryTime axisTime neighborTime centerTime evalTime
      measureTime scanTime bufTime divTime duration
    gcongr
  apply hi.trans
  unfold poly iterTime advanceTime retryTime tryTime axisTime neighborTime centerTime evalTime
    measureTime scanTime bufTime divTime duration
  ring_nf
  have hx (i : ℕ) (hi : i ≤ 19) : W^i ≤ W^19 := Nat.pow_le_pow_right (by omega) hi
  have hl0 : 1 ≤ W^19 := one_le_pow₀ (by omega)
  have hl1 : W ≤ W^19 := Nat.le_pow (by decide)
  have hl2 := hx 2 (by decide)
  have h15 := hx 15 (by decide)
  have h16 := hx 16 (by decide)
  have h17 := hx 17 (by decide)
  have h18 := hx 18 (by decide)
  apply le_trans (b := 65536*W^19)
  · omega
  · erw [pow_succ' W 19]; exact Nat.mul_le_mul_right _ hb

end NormANN.Asm
