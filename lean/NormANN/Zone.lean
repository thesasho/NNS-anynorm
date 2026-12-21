import NormANN.Children

namespace NormANN.Asm
open WordRam

def arena (n d k : ℕ) := retained n d k+18*n

structure Segment (n d k src dst len : ℕ) : Prop where
  low : retained n d k ≤ src
  low' : retained n d k ≤ dst
  end1 : src+len ≤ arena n d k
  end2 : dst+len ≤ arena n d k
  sep : src+len ≤ dst ∨ dst+len ≤ src

def quota (s : ℕ) := if s = 0 then 1 else 4*s-1
def capacity (d k s : ℕ) := stride d k*quota s
def footprint (d k a src dst s i : ℕ) :=
  span a (capacity d k s) i ∨ span src s i ∨ span dst s i

theorem stride_min (d k : ℕ) (hd : 0 < d) : 5 ≤ stride d k := by
  have hl : 1 ≤ levels d := by unfold levels; omega
  have hc : 0 < 20*digits d k := by unfold digits; omega
  have ht : 0 < (base d k)^14 := by unfold base; positivity
  have hp : 0 < levels d * ((base d k)^14 * (20*digits d k * (d*1))) := by positivity
  have hq : 0 < levels d*d*1 := by positivity
  unfold stride sampleWords; omega

theorem cap_ge (d k r : ℕ) : stride d k ≤ capacity d k r :=
  Nat.le_mul_of_pos_right _ (by unfold quota; split <;> omega)

theorem cap_children (d k : ℕ) (h : x+y ≤ s) (hx : x < s) (hy : y < s) (hs : 2 ≤ s) :
    stride d k + capacity d k x + capacity d k y ≤ capacity d k s := by
  have hq : 1+quota x+quota y ≤ quota s := by
    unfold quota; split_ifs <;> omega
  simpa only [mul_add,mul_one] using! Nat.mul_le_mul_left (stride d k) hq

structure Zone (n d k a src dst sz : ℕ) : Prop where
  lo : 4*d*n ≤ a
  pos : 0 < a
  endAt : a+capacity d k sz ≤ retained n d k
  seg : Segment n d k src dst sz

namespace Zone
variable (h : Zone n d k a src dst sz)
include h

theorem upper : a+stride d k ≤ retained n d k := by
  have := h.endAt; have := cap_ge d k sz; omega

theorem left (hs : x ≤ sz) (hb : stride d k+capacity d k x ≤ capacity d k sz) :
    Zone n d k (a+stride d k) dst src x := by
  obtain ⟨hl,hp,he,lo,hi,ha,hb',sep⟩ := h
  exact ⟨by omega,by omega,by omega,hi,lo,by omega,by omega,by omega⟩

theorem right (hs : x+y ≤ sz) (hb : stride d k+capacity d k x+capacity d k y ≤ capacity d k sz) :
    Zone n d k (a+stride d k+capacity d k x) (dst+x) (src+x) y := by
  obtain ⟨hl,hp,he,lo,hi,ha,hb',sep⟩ := h
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem exclude (i : ℕ) (hi : i < 4*d*n) : ¬ footprint d k a src dst sz i := by
  obtain ⟨hl,_,_,lo,hi',_⟩ := h
  have hle : 4*d*n ≤ retained n d k := Nat.le_add_right ..
  unfold footprint span; omega

end Zone

theorem mask_fit (hr : 0 < r) (fit : 4096*r < modulus w) : 2^Nat.clog 2 r < modulus w := by
  by_cases h : r = 1
  · rw [h,Nat.clog_one_right,pow_zero]; omega
  have hp := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega : 1 < r)
  have he := Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < r))
  rw [← he,pow_succ]; omega

def drawSpan (d k : ℕ) := 1+sampleWords d k
def blockSpan (d k : ℕ) := trialCap k * drawSpan d k
def treeRand (n d k i : ℕ) := height n * blockSpan d k * i

theorem end_of_tree (i : Fin (copies n k)) (d : ℕ) :
    root n d k i.val + treeWords n d k ≤ retained n d k := by
  have he := Nat.mul_le_mul_left (treeWords n d k) i.isLt
  rw [Nat.mul_succ] at he
  unfold retained root; omega

theorem root_zone (i : Fin (copies n k)) (hd : 0 < d) (hn : 0 < n) :
    Zone n d k (root n d k i.val) (retained n d k) (retained n d k+n) n := by
  have hl : 4*d*n ≤ root n d k i.val := Nat.le_add_right ..
  have hp : 0 < 4*d*n := by positivity
  have hm : capacity d k n ≤ treeWords n d k := Nat.mul_le_mul_left _ (by unfold quota; split <;> omega)
  refine ⟨hl,hp.trans_le hl,(Nat.add_le_add_left hm _).trans (end_of_tree i d),le_rfl,
    Nat.le_add_right ..,?_,?_,.inl le_rfl⟩ <;> unfold arena <;> omega

/-- A queued job occupies the first five words of its future node. -/
structure Job (m : ℕ → Word w) (a src dst sz rand next : ℕ) : Prop where
  first : m a = word w src
  second : m (a+1) = word w dst
  size : m (a+2) = word w sz
  tape : m (a+3) = word w rand
  link : m (a+4) = word w next

variable {m t : ℕ → Word w}

theorem Job.frame (h : Job m a src dst sz rand next)
    (he : ∀ i, a ≤ i → i < a+5 → t i = m i) : Job t a src dst sz rand next :=
  ⟨(he a le_rfl (by omega)).trans h.first,(he _ (by omega) (by omega)).trans h.second,
    (he _ (by omega) (by omega)).trans h.size,(he _ (by omega) (by omega)).trans h.tape,
    (he _ (by omega) (by omega)).trans h.link⟩

end NormANN.Asm
