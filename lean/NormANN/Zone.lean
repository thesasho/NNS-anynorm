import NormANN.Deposit
namespace NormANN.Asm
open WordRam Exp
set_option maxRecDepth 4096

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
  simpa only [mul_add,mul_one] using Nat.mul_le_mul_left (stride d k) hq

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

theorem atRecord (i : ℕ) (_hi : a ≤ i) (hj : i < a+capacity d k sz) :
    i < arena n d k := hj.trans_le (h.endAt.trans (Nat.le_add_right ..))

omit h in
theorem trial (i : ℕ) (hi : trialRegion d k a dst sz i) : footprint d k a src dst sz i := by
  have hh := cap_ge d k sz
  unfold stride at hh
  unfold trialRegion span at hi
  unfold footprint span; omega
end Zone

/-- A queued job occupies the first five words of its future node. -/
def job (w src dst sz rand next : ℕ) : List (Word w) :=
  [word w src,word w dst,word w sz,word w rand,word w next]

structure Job (m : Store w) (a src dst sz rand next : ℕ) : Prop where
  first : m.data a = word w src
  second : m.data (a+1) = word w dst
  size : m.data (a+2) = word w sz
  tape : m.data (a+3) = word w rand
  link : m.data (a+4) = word w next

variable {m t : Store w}

theorem Deposited.job (h : Deposited m t a (Asm.job w src dst sz rand next)) :
    Job t a src dst sz rand next :=
  ⟨h.contents 0 (by simp [Asm.job]),h.contents 1 (by simp [Asm.job]),h.contents 2 (by simp [Asm.job]),
    h.contents 3 (by simp [Asm.job]),h.contents 4 (by simp [Asm.job])⟩

theorem Job.frame (h : Job m a src dst sz rand next)
    (he : ∀ i, a ≤ i → i < a+5 → t.data i = m.data i) : Job t a src dst sz rand next :=
  ⟨(he a le_rfl (by omega)).trans h.first,(he _ (by omega) (by omega)).trans h.second,
    (he _ (by omega) (by omega)).trans h.size,(he _ (by omega) (by omega)).trans h.tape,
    (he _ (by omega) (by omega)).trans h.link⟩

theorem Deposited.writes {xs : List (Word w)} (h : Deposited m t a xs)
    (k b : ℕ) (A : ℕ → Prop) (ha : ∀ i, a ≤ i → i < a+xs.length → A i) :
    Writes m t k b A := by
  refine ⟨fun i _ => congrFun h.loc i,fun i _ hi => h.keep i ?_⟩
  by_cases e : i < a
  · exact .inl e
  · exact .inr (by by_contra hh; exact hi (ha _ (by omega) (by omega)))

end NormANN.Asm
