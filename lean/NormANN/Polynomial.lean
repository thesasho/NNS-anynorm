import NormANN.Records
namespace NormANN

structure Scale (d k W : ℕ) : Prop where
  dim : 1024*d ≤ W
  par : 65536*k ≤ W
  lev : levels d ≤ W
  big : 65536 ≤ W
  cap : trialCap k ≤ W
  retries : (chosen d k).retries ≤ W^2
  steps : (chosen d k).T = W^14

theorem scale_base (hd : 1 ≤ d) (hk : 1 ≤ k) : Scale d k (base d k) := by
  have hl := (base_le hd hk).1
  have h := Nat.le_mul_of_pos_left k hd
  have h' := Nat.le_mul_of_pos_right d hk
  have hb : 65536 ≤ base d k := by omega
  refine ⟨by omega,by omega,by have := levels_le d hd; omega,hb,?_,?_,rfl⟩
  · unfold trialCap; have := Nat.log2_le_self k; omega
  · change 20*digits d k ≤ _
    rw [sq]
    exact Nat.mul_le_mul (by omega) Nat.lt_two_pow_self.le

namespace Scale
variable (h : Scale d k W)
include h

theorem absorb {i : ℕ} : 16*W^i ≤ W^(i+1) := by
  rw [pow_succ,mul_comm]
  exact Nat.mul_le_mul_left _ (by have := h.big; omega)

theorem dim_le : d ≤ W := by have := h.dim; omega

theorem schedule :
    (levels d) * ((chosen d k).T * ((chosen d k).retries * (d*1))) ≤ W^18 := by
  rw [h.steps,Nat.mul_one]
  exact (Nat.mul_le_mul h.lev (Nat.mul_le_mul_left _
    (Nat.mul_le_mul h.retries h.dim_le))).trans (by exact le_of_eq (by ring))

theorem records : stride d k ≤ W^19 := by
  have h1 : levels d*d ≤ W^18 := (Nat.mul_le_mul h.lev h.dim_le).trans
    (by rw [← sq]; exact Nat.pow_le_pow_right (by have := h.big; omega) (by decide))
  have h2 := h.schedule
  have : 16*W^18 ≤ W^19 := h.absorb (i := 18)
  have := h.big
  have := Nat.le_pow (a := W) (b := 18) (by decide)
  unfold stride sampleWords; change levels d * ((base d k)^14 * (20*digits d k * (d*1))) ≤ _ at h2; omega

theorem slots : 1+(2*d+1)*levels d*(chosen d k).T*(chosen d k).retries ≤ W^19 := by
  have a : 2*d+1 ≤ 3*W := by have := h.big; have := h.dim_le; omega
  have ht : (2*d+1)*levels d*(chosen d k).T*(chosen d k).retries ≤ 3*W^18 := by
    rw [h.steps]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul a h.lev)) h.retries).trans
      (by exact le_of_eq (by ring))
  have : 16*W^18 ≤ W^19 := h.absorb (i := 18)
  have := h.big
  have := Nat.le_pow (a := W) (b := 18) (by decide)
  omega

theorem rand : randomWords n d k ≤ copies n k * (height n * W^20) := by
  unfold randomWords
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  have h1 : 1+sampleWords d k ≤ W^19 := (by have hr := h.records; unfold stride at hr; omega)
  exact (Nat.mul_le_mul h.cap h1).trans (by exact (pow_succ' W 19).symm.le)

theorem keep : retained n d k ≤ n * copies n k * W^20 := by
  have hc : 0 < copies n k := by unfold copies repeatUnits; positivity
  have h1 := Nat.mul_le_mul_right n (show d ≤ W^19 from h.dim_le.trans (Nat.le_pow (by decide)))
  have h2 := Nat.le_mul_of_pos_right (W^19*n) hc
  have h3 := Nat.mul_le_mul_right (copies n k) (Nat.mul_le_mul_right (4*n) h.records)
  have h4 := Nat.mul_le_mul_right (n*copies n k) (h.absorb (i := 19))
  norm_num only [Nat.reduceAdd] at h4
  unfold retained root treeWords
  linarith only [h1,h2,h3,h4, Nat.zero_le (W^19*n*copies n k)]
end Scale

end NormANN
