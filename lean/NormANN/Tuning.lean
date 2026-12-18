import NormANN.Mesh
namespace NormANN
noncomputable section

def θ (k : ℕ) : ℝ := 1/(4194304*k)
def digits (d k : ℕ) := 30+Nat.clog 2 (d*k)
def base (d k : ℕ) := 2^digits d k

theorem levels_le (d : ℕ) (hd : 1 ≤ d) : levels d ≤ 5*d := by
  have : Nat.clog 4 (4*d) ≤ 4*d :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 4)).mpr
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _))
  unfold levels; omega

theorem digits_le (hd : 1 ≤ d) (hk : 1 ≤ k) :
    32*digits d k ≤ 992*Nat.clog 2 (2*d*k) := by
  have h : 2 ≤ 2*d*k := by rw [mul_assoc]; have : 1 ≤ d*k := Nat.mul_pos hd hk; omega
  have := Nat.clog_pos (by decide : 1 < 2) h
  have := Nat.clog_mono_right 2 (show d*k ≤ 2*d*k by rw [mul_assoc]; omega)
  unfold digits; omega

theorem base_le {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    2^30*(d*k) ≤ base d k ∧ base d k ≤ 2^31*(d*k) := by
  have dk : 1 ≤ d*k := Nat.mul_pos hd hk
  have hr : 2^Nat.clog 2 (d*k) ≤ 2*(d*k) := by
    rcases eq_or_lt_of_le dk with he|he
    · rw [← he]; simp
    · have ht := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) he
      have hp := Nat.clog_pos (by decide : 1 < 2) he
      have heq : (Nat.clog 2 (d*k)).pred+1 = Nat.clog 2 (d*k) := Nat.succ_pred_eq_of_pos hp
      rw [← heq,pow_succ]; omega
  unfold base digits
  rw [pow_add]
  constructor
  · exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)
  · omega

def config (u : ℕ) : Config :=
  let w : ℕ := 2^u
  let x : ℝ := w
  ⟨32*u,w^10,w^14,20*u,x,1/x^7,1/x^19,1/x^8,1/x^5⟩

theorem tuning (hd : 1 ≤ d) (u : ℕ) (hw : 1024*d ≤ 2^u) :
    (config u).Tuned d (1/(2^u:ℝ)^4) (1/(2^u:ℝ)) := by
  let x : ℝ := 2^u
  have h : 1024*(d:ℝ) ≤ x := by unfold x; exact_mod_cast hw
  have h' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < x := by positivity
  have hx : 1024 ≤ x := by linarith
  have h1 : 1 ≤ x := by linarith
  have h2 : (d:ℝ) ≤ x := by linarith
  have hl : (levels d:ℝ) ≤ 5*d := by exact_mod_cast levels_le d hd
  have hl' : (levels d:ℝ) ≤ x := by linarith
  have he : (2:ℝ)^(32*u) = x^32 := by rw [mul_comm,pow_mul]
  have hr : (1/4:ℝ)^(20*u) = 1/x^40 := by
    rw [div_pow,one_pow,show (4:ℝ) = 2^2 by norm_num,← pow_mul,
      show 2*(20*u) = u*40 by omega,pow_mul]
  have pow (n : ℕ) (hn : 1 ≤ n) : x ≤ x^n := by simpa using pow_le_pow_right₀ h1 hn
  have cube : 162*(d:ℝ)^2 ≤ x^3 := by
    calc
      _ ≤ x*x^2 := by gcongr; linarith
      _ = _ := by ring
  have sq : 60*(d:ℝ) ≤ x^2 := by linarith [pow 2 (by decide)]
  refine ⟨⟨⟨hd,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    try simp only [config,Nat.cast_pow,Nat.cast_ofNat,he,hr]

  all_goals try positivity
  all_goals try simp only [show (2:ℝ)^u = x by rfl]
  all_goals try field_simp
  · exact one_le_pow₀ h1
  · linarith
  · linarith [sq_nonneg (d:ℝ)]
  · linarith [sqrt_dim_le d]
  · linarith [pow 5 (by decide)]
  · linarith
  · linarith
  · linarith
  · linarith [pow 4 (by decide)]
  · exact h1
  · linarith
  · have hc := pow_le_pow_right₀ h1 (show 3 ≤ 28 by decide)
    nlinarith
  · linarith [pow 3 (by decide)]
  · linarith [pow 25 (by decide)]

def chosen (d k : ℕ) := config (digits d k)
def bins (d k : ℕ) := (base d k)^4

instance chosen_pos : NeZero (chosen d k).P := by
  constructor
  simp [chosen,config]

instance bins_pos : NeZero (bins d k) := by
  constructor
  simp [bins,base]

theorem choose (hd : 1 ≤ d) (hk : 1 ≤ k) :
    (chosen d k).Tuned d (1/(base d k:ℝ)^4) (1/(base d k:ℝ)) ∧
    1/(base d k:ℝ) ≤ θ k/2 ∧
    (levels d*d:ℝ)/bins d k ≤ θ k/4 := by
  have hlo := (base_le hd hk).1
  have hl : 1024*d ≤ base d k := by
    have : d ≤ d*k := Nat.le_mul_of_pos_right d hk
    omega
  have hl' : 16777216*k ≤ base d k := by
    have : k ≤ d*k := Nat.le_mul_of_pos_left k hd
    omega
  refine ⟨by simpa [chosen,base] using tuning hd (digits d k) hl,?_⟩
  have h : (1024:ℝ)*d ≤ base d k := by exact_mod_cast hl
  have h' : (16777216:ℝ)*k ≤ base d k := by exact_mod_cast hl'
  have h0 : (0:ℝ) < base d k := by unfold base; positivity
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hm : (levels d:ℝ) ≤ 5*d := by exact_mod_cast levels_le d hd
  constructor
  · unfold θ
    field_simp
    linarith
  · unfold θ bins
    rw [Nat.cast_pow]
    field_simp
    calc
      _ = (levels d:ℝ) * d * (16777216*k) := by ring
      _ ≤ (base d k:ℝ) * base d k * base d k := by gcongr ?_ * ?_ * ?_ <;> linarith
      _ = (base d k:ℝ)^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)

theorem config_mesh (u : ℕ) :
    ∃ n : ℤ, 2 = (config u).mesh * n := by
  refine ⟨32*((2:ℤ)^u)^15,?_⟩
  simp only [Config.mesh,config]
  push_cast
  field_simp
  ring

theorem config_output_mesh (u : ℕ) :
    ((config u).T:ℝ)⁻¹ * (config u).mesh = 1/(2:ℝ)^(29*u+4) := by
  simp only [Config.mesh,config]
  push_cast
  rw [pow_add,show 29*u=u*29 by omega,pow_mul]
  field_simp
  ring

end

end NormANN
