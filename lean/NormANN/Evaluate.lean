import NormANN.Optimizer
namespace NormANN
open GridTrial FiniteProbability
noncomputable section
namespace Config

structure Tuned (c : Config) (d : ℕ) (κ η : ℝ) : Prop extends c.Valid d where
  kpos : 0 ≤ κ
  ksmall : κ ≤ 1/4
  epos : 0 ≤ η
  esmall : η ≤ 1
  input : 2*levels d*κ ≤ (η/2)^2
  bits : 2*((d:ℝ)+1)*d ≤ κ*2^c.b
  error : levels d * (2*c.e) ≤ (η/4)^2
  prob : levels d * (c.T * (1/4:ℝ)^c.retries) ≤ η/8

variable (c : Config) (a : Tuple d → ℤ)

def component (v : Vec d) (i : Fin (levels d)) :=
  c.solve (computed a c.b c.A c.δ c.h (2^i.val) v)

def abort (v : Vec d) (ω : c.Seed d) :=
  ∃ i, c.component a v i (ω i) = none

open scoped Classical in
def evaluate (v : Vec d) (ω : c.Seed d) : Image d (levels d) :=
  if c.abort a v ω then 0 else pack fun i => (c.component a v i (ω i)).getD 0

def apply (B R : ℕ) (z : Tuple d) : c.Seed d → Image d (levels d) :=
  c.evaluate a (rationalVec (normalize a c.b B R z))

variable {a} {N : John d} {κ η : ℝ}

theorem abort_bound [NeZero c.P] (ha : Accurate N c.b a) (hc : c.Tuned d κ η)
    {v : Vec d} (hv : N v ≤ 1) :
    probability (c.abort a v) ≤ η/8 := by
  have h := tail_union (fun i (w : c.Tape d) => c.component a v i w = none)
    (fun i => c.failed hc.toValid (N.nearby v (by positivity : 0 ≤ (2:ℝ)^i.val)
      (scale_bound hc.grid.dim i)) (objective ha hc.bound hc.size (by positivity)
      (scale_bound hc.grid.dim i) hc.grid.hd hc.grid.hh hc.prec hv))
  rw [Fintype.card_fin] at h
  exact h.trans hc.prob

theorem complete (ha : Accurate N c.b a) (hc : c.Tuned d κ η)
    {v : Vec d} (hv : N v ≤ 1) (ω : c.Seed d) (ok : ¬ c.abort a v ω) :
    ‖c.evaluate a v ω - N.F (levels d) v‖ ≤ η/4 := by
  rw [evaluate,ite_eq_right ok,John.F]
  have hp := hc.epos
  apply le_of_sq_le_sq _ (by positivity)
  rw [pack_distance]
  refine le_trans ?_ hc.error
  have hc' : (levels d:ℝ) = (Finset.univ : Finset (Fin (levels d))).card := by simp
  rw [hc', ← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro i _
  have h : c.component a v i (ω i) ≠ none := fun e => ok ⟨i,e⟩
  obtain ⟨u,hu⟩ := Option.ne_none_iff_exists'.mp h
  rw [hu,Option.getD_some]
  exact c.solved hc.toValid hv (by positivity) (scale_bound hc.grid.dim i)
    (objective ha hc.bound hc.size (by positivity) (scale_bound hc.grid.dim i)
      hc.grid.hd hc.grid.hh hc.prec hv) (ω i) hu

theorem accuracy [NeZero c.P] (ha : Accurate N c.b a) (hc : c.Tuned d κ η)
    (B : ℕ) (hR : 0 < R) (z : Tuple d) :
    (∀ ω, ‖c.apply a B R z ω‖ ≤ 2) ∧
    mean (fun ω => ‖c.apply a B R z ω - N.G R (decode B z)‖) ≤ η := by
  classical
  have hr : 0 < (R:ℝ) := by exact_mod_cast hR
  have hb := N.bounded hr (decode B z)
  obtain ⟨_,_,hv,hv'⟩ := grid_guarantees ha hc.grid.dim hR z B hc.kpos hc.ksmall
    hc.epos hc.input hc.bits
  let v := rationalVec (normalize a c.b B R z)
  unfold apply
  constructor
  · intro ω
    by_cases h : c.abort a v ω
    · rw [evaluate,ite_eq_left h]; simp
    · have hl := (N.energy (levels d) v).2
      have hu := c.complete ha hc hv ω h
      have ht := norm_sub_norm_le (c.evaluate a v ω) (N.F (levels d) v)
      change ‖c.evaluate a v ω‖ ≤ _
      nlinarith [hc.esmall]
  calc
    _ ≤ mean (fun ω => if c.abort a v ω then 2 else 3*η/4) := by
      apply mean_mono
      intro ω
      split
      · rename_i h
        rw [evaluate,ite_eq_left h,zero_sub,norm_neg]
        nlinarith
      · rename_i h
        exact (norm_sub_le_norm_sub_add_norm_sub _ (N.F (levels d) v) _).trans
          (by linarith [c.complete ha hc hv ω h])
    _ ≤ η := by
      rw [mean_ite]
      nlinarith [c.abort_bound ha hc hv,probability_nonneg (c.abort a v),hc.epos]

end Config
end
end NormANN
