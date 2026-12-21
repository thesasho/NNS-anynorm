import NormANN.Size
namespace NormANN
open FiniteProbability
noncomputable section
set_option synthInstance.maxSize 2048

def survive (k : ℕ) : ℝ := 1 - 1/(4096*(k:ℝ))

theorem survival (hk : 1 ≤ k) : 0 < survive k ∧ 4095/4096 ≤ survive k ^ k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have he : 1/(4096*(k:ℝ)) ≤ 1/4096 := by gcongr; linarith
  unfold survive
  refine ⟨by linarith,?_⟩
  rw [sub_eq_add_neg]
  refine le_trans ?_ (one_add_mul_le_pow (by linarith) k)
  have : (k:ℝ)*(1/(4096*(k:ℝ))) = 1/4096 := by field_simp
  linarith

theorem child_rate {p : ℝ} {a b : ℕ} (hk : 1 ≤ k) (hp : 0 ≤ p)
    (ha : (a:ℝ)*p^k ≤ 1) (hb : (b:ℝ) ≤ 4095/4096*a) :
    (b:ℝ)*(p/survive k)^k ≤ 1 := by
  obtain ⟨h1,h2⟩ := survival hk
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  linarith [mul_le_mul_of_nonneg_right hb (pow_nonneg hp k)]

theorem rate_le_one {p : ℝ} {s : ℕ} (hs : 1 ≤ s) (hp : 0 ≤ p)
    (ha : (s:ℝ)*p^k ≤ 1) (hk : 1 ≤ k) : p ≤ 1 := by
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  by_contra! h
  have hh := pow_le_pow_right₀ h.le hk
  rw [pow_one] at hh
  nlinarith

theorem branch_probability {Ω W : Type*} [Fintype Ω] [Nonempty Ω] [Fintype W] [Nonempty W]
    (good : Ω → Prop) (ok : Ω → W → Prop) {p a : ℝ}
    (hp : 0 ≤ p) (ha : 0 < a) (hg : a ≤ probability good)
    (h : ∀ w, good w → p/a ≤ probability (ok w)) :
    p ≤ mean (fun w => probability (ok w)) := by
  classical
  have hh : mean (fun w => if good w then p/a else 0) ≤
      mean (fun w => probability (ok w)) := by
    apply mean_mono
    intro w
    split
    · exact h w (by assumption)
    · exact probability_nonneg _
  rw [mean_ite good,mul_zero,add_zero] at hh
  exact le_trans (by rw [mul_div_cancel₀ _ ha.ne']) <|
    le_trans (mul_le_mul_of_nonneg_right hg (div_nonneg hp ha.le)) hh

namespace Setup
variable {S : Setup d} {N : John d}

theorem Valid.tree_success (h : S.Valid N) (P : Fin n → Tuple d) (q : Tuple d)
    (i : Fin n) (hn : N (S.point q - S.point (P i)) ≤ 1)
    (t : ℕ) (X : Group n) (hi : i ∈ X) (ht : Enough X.card t) {p : ℝ} (hp : 0 ≤ p)
    (hr : (X.card:ℝ)*p^S.k ≤ 1) :
    p ≤ probability (fun u => (S.search P q (S.grow P t X u)).isSome) := by
  induction t generalizing X p with
  | zero =>
    simp [Enough] at ht
    simp [ht] at hi
  | succ t ih =>
    have hx : X.Nonempty := ⟨i,hi⟩
    by_cases hs : X.card ≤ 1
    · have hei := Finset.card_le_one_iff.mp hs (X.min'_mem hx) hi
      simpa [grow,hx,hs,hei,search,h.singleton hn] using!
        rate_le_one hx.card_pos hp hr h.hk
    rw [probability_cons]
    apply branch_probability (S.Good P X (P i) q) _ hp (survival h.hk).1
      (h.node_success P X hx hn)
    rintro w ⟨r,he,hsafe⟩
    have hs' := node_shrinks hx he
    have hl := (survival h.hk).1
    have hh : 2 ≤ X.card := by omega
    cases e : S.route P r q with
    | inl j =>
      have he' : (1:ℝ) ≤ 4095/4096*X.card := by
        linarith [show (2:ℝ) ≤ X.card by exact_mod_cast hh]
      have hr' := child_rate (b := 1) h.hk hp hr (by simpa using! he')
      simpa [grow,hx,hs,he,search,e] using! rate_le_one (by decide : 1 ≤ 1)
        (div_nonneg hp hl.le) hr' h.hk
    | inr b =>
      have hi' : i ∈ S.child P X r b := Finset.mem_filter.mpr ⟨hi,hsafe b e⟩
      have hr' := child_rate h.hk hp hr (hs' b)
      simpa only [grow,dite_eq_left hx,ite_eq_right hs,Fin.cons_zero,he,search,e,Fin.cons_succ] using!
        ih _ hi' (hs'.enough P b ht) (div_nonneg hp hl.le) hr'

end Setup
end
end NormANN
