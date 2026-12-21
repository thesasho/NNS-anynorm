import NormANN.Descent
namespace NormANN
open GridTrial Descent FiniteProbability
noncomputable section

theorem scale_bound (hd : 1 ≤ d) (i : Fin (levels d)) :
    (2:ℝ)^i.val ≤ 4*Real.sqrt d := by
  have h : 1 < 4*d := by omega
  have he := Nat.pow_pred_clog_lt_self (by decide : 1 < 4) h
  have hi : i.val ≤ (Nat.clog 4 (4*d)).pred+1 := by
    have := i.isLt; unfold levels at this; exact (Nat.le_of_lt_succ this).trans (by cases Nat.clog 4 (4*d) <;> simp)
  have hq := Nat.pow_le_pow_right (by decide : 0 < 4) hi
  rw [pow_succ] at hq
  have hh : 4^i.val ≤ 16*d := by omega
  apply le_of_sq_le_sq _ (by positivity)
  rw [← pow_mul,Nat.mul_comm,pow_mul,show (2:ℝ)^2 = 4 by norm_num,
      mul_pow,Real.sq_sqrt (by positivity),show (4:ℝ)^2 = 16 by norm_num]
  exact_mod_cast hh

theorem John.prox_box (N : John d) (s : ℝ) {v : Vec d} (hv : N v ≤ 1) :
    Box 2 (N.prox s v) := by
  have h := (N.H_upper s v).trans hv
  rw [H,J] at h
  have hl : ‖N.prox s v‖ ≤ 2 := by
    nlinarith [N.nonneg (v-s • N.prox s v)]
  intro i
  rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le _ _).trans hl

structure Config where
  b : ℕ
  P : ℕ
  T : ℕ
  retries : ℕ
  A : ℝ
  δ : ℝ
  h : ℝ
  t : ℝ
  e : ℝ

structure Config.Valid (c : Config) (d : ℕ) : Prop where
  grid : Params d c.P (8*d) c.δ c.h
  bound : 0 < c.A
  size : 13*Real.sqrt d ≤ c.A
  prec : c.A*(d+1) / 2^c.b ≤ c.δ*c.h/32
  step : 0 < c.t
  tol : 0 < c.e
  bias : (2*(8*d:ℝ)+4*d)*c.δ ≤ c.e/3
  quad : c.t*(8*d+d:ℝ)^2 ≤ c.e/2
  length : 0 < c.T
  long : 3 ≤ c.t*c.T*c.e

namespace Config
variable (c : Config)

abbrev Draw (d : ℕ) := Fin d → Fin c.P
abbrev Block (d : ℕ) := Fin c.retries → c.Draw d
abbrev Tape (d : ℕ) := Fin c.T → c.Block d
abbrev Seed (d : ℕ) := Fin (levels d) → c.Tape d

open scoped Classical in
def attempt (K : Vec d → ℝ) (x : Vec d) (j : c.Draw d) : Option (Vec d) :=
  let z := perturb x c.h j
  if Accept K c.δ c.h z then some (gradient K c.h z) else none

def next (K : Vec d → ℝ) (x : Vec d) (ω : c.Block d) :=
  (firstSome (c.attempt K x) c.retries ω).map (fun g => project (x-c.t • g))

def solve (K : Vec d → ℝ) (ω : c.Tape d) :=
  (sumRun (c.next K) c.T 0 ω).map (fun u => (c.T:ℝ)⁻¹ • u)

theorem next_inside {K : Vec d → ℝ} (x : Vec d) (ω : c.Block d) (y : Vec d)
    (_ : Box 2 x) (h : c.next K x ω = some y) : Box 2 y := by
  rw [next,Option.map_eq_some_iff] at h
  obtain ⟨g,_,rfl⟩ := h
  exact inside _

theorem next_failure [NeZero c.P] (hc : c.Valid d)
    {K J : Vec d → ℝ} (hj : Nearby J (8*d)) (acc : Approx J K c.δ c.h)
    (x : Vec d) (hx : Box 2 x) :
    probability (fun ω : c.Block d => c.next K x ω = none) ≤ (1/4)^c.retries := by
  let E (j : c.Draw d) := ¬ Accept K c.δ c.h (perturb x c.h j)
  have eq : (fun ω : c.Block d => c.next K x ω = none) =
      (fun ω : c.Block d => ∀ i, E (ω i)) := by
    funext ω; apply propext
    simp [next,firstSome_none,E,attempt]
  rw [eq,probability_all]
  exact pow_le_pow_left₀ (probability_nonneg _) (GridTrial.failure hc.grid hx hj acc) _

theorem failed [NeZero c.P] (hc : c.Valid d)
    {K J : Vec d → ℝ} (hj : Nearby J (8*d)) (acc : Approx J K c.δ c.h) :
    probability (fun ω : c.Tape d => c.solve K ω = none) ≤ c.T * (1/4:ℝ)^c.retries := by
  simpa [solve] using! Descent.failure (by positivity : 0 ≤ (1/4:ℝ)^c.retries)
    (c.next K) (c.next_inside (K := K)) (c.next_failure hc hj acc) c.T 0 (by intro i; simp)

theorem solved (hc : c.Valid d) {N : John d} {K : Vec d → ℝ} {v : Vec d} {s : ℝ}
    (hv : N v ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 4*Real.sqrt d)
    (acc : Approx (N.J s v) K c.δ c.h)
    (ω : c.Tape d) {u : Vec d} (ok : c.solve K ω = some u) :
    ‖u-N.prox s v‖^2 ≤ 2*c.e := by
  rw [solve,Option.map_eq_some_iff] at ok
  obtain ⟨u,hu,rfl⟩ := ok
  refine finish hs hv hc.step (c.next K) ?_ _ hc.length hc.long ω u hu
  intro x j z hx hz
  have hin := c.next_inside x j z hx hz
  rw [next,Option.map_eq_some_iff] at hz
  obtain ⟨g,hg,rfl⟩ := hz
  obtain ⟨i,hi⟩ := firstSome_witness _ _ _ _ hg
  unfold attempt at hi
  dsimp only at hi
  split at hi
  · rename_i hgood
    cases hi
    obtain ⟨hle,hlo⟩ := certificate hc.grid hx (N.nearby v hs hs') acc (j i) hgood
    exact ⟨hin,descent (N.prox_box s hv) hc.step hc.tol hc.quad
      ⟨hle,fun y hy => by linarith [hlo y hy,hc.bias]⟩⟩
  · contradiction

end Config
end
end NormANN
