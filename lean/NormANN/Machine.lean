import NormANN.Examples
namespace NormANN
open WordRam

variable {p : Program} {oracle : Tuple d → ℤ} {ρ : RandomMemory w}
  {b r m c : ℕ} {l : Limits} {s t : Machine w}

/-- Exactly one possible terminal execution including all charges. -/
theorem Exec.unique (h : Exec p oracle ρ b r l s t m c)
    (g : Exec p oracle ρ b r l s u m' c') : t = u ∧ m = m' ∧ c = c' := by
  induction h generalizing u m' c' with
  | halt halted => cases g with
    | halt => exact ⟨rfl,rfl,rfl⟩
    | next h _ _ _ => simp [halted] at h
  | next step _ _ _ ih => cases g with
    | halt h => simp [step] at h
    | next h _ _ rest =>
      cases (StepResult.next.inj (step.symm.trans h)).1
      obtain ⟨rfl,rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl,rfl⟩

theorem Exec.frame (h : Exec p oracle ρ b r l s t m c) (a : Addr w)
    (outside : a.toNat < r ∨ l.words ≤ a.toNat) : t.mem a = s.mem a := by
  induction h with
  | halt => rfl
  | @next s t u event _ _ step mem _ _ ih =>
    rw [ih]
    unfold tick at step
    split at step
    · cases step; rfl
    · apply step_frame step
      cases event with
      | none => simp
      | some ev =>
        cases ev <;> simp [Access.writeAddress]
        intro eq
        subst a
        simp only [Permitted] at mem
        omega

/-- Setting the random limit to zero makes execution invariant under a new image. -/
theorem Exec.no_random (h : Exec p oracle ρ b r l s t m c)
    (z : l.random = 0) (ρ' : RandomMemory w) : Exec p oracle ρ' b r l s t m c := by
  induction h with
  | @halt s hs =>
    apply Exec.halt
    unfold tick at hs ⊢
    split at hs <;> rename_i hp
    · contradiction
    · rw [ite_eq_right hp, step_random_agreement p.code ρ ρ' s]; exact hs
      simp [hs, StepResult.accesses]
  | @next s t u event _ _ hs mem port _ ih =>
    refine Exec.next (event := event) ?_ mem port ih
    unfold tick at hs ⊢
    split at hs <;> rename_i hp
    · rw [ite_eq_left hp]; exact hs
    · rw [ite_eq_right hp, step_random_agreement p.code ρ ρ' s]; exact hs
      cases event with
      | none => simp [hs, StepResult.accesses]
      | some ev => cases ev <;> simp_all [Permitted, StepResult.accesses]

theorem port_value {i : ℤ} (h : 2*|i| < (2^w : ℕ)) :
    (BitVec.ofInt w i).toInt = i := by
  have := le_abs_self i
  have := neg_le_abs i
  rw [BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le <;> omega

theorem oracle_range {N : John d} (ha : Accurate N b oracle) {z : Tuple d} (hz : InBox b z) :
    -1 ≤ oracle z ∧ oracle z ≤ (d:ℤ) * 2^b + 1 := by
  obtain ⟨lo,hi⟩ := abs_le.mp (ha z hz)
  have hc : ‖vec z‖ ≤ Real.sqrt d * 2^b := by
    apply box_euclidean (by positivity)
    intro i
    simp only [vec,PiLp.toLp_apply]
    exact_mod_cast hz i
  have hd : Real.sqrt d ≤ d := by
    by_cases h : d = 0
    · simp [h]
    have h1 : (1:ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith⟩
  have hb := (N.upper (vec z)).trans (hc.trans (mul_le_mul_of_nonneg_right hd (by positivity)))
  have hn := N.nonneg (vec z)
  constructor
  · exact_mod_cast (show (-1:ℝ) ≤ oracle z by linarith)
  · exact_mod_cast (show (oracle z:ℝ) ≤ d * (2:ℝ)^b + 1 by linarith)

theorem checked_port {N : John d} (ha : Accurate N b oracle)
    (space : (s.regs 0).toNat + d ≤ l.words)
    (grid : InBox b (buffer s d))
    (fit : 2 * (d * 2^b + 1) < 2^w) : PortOK b oracle s l.words := by
  refine ⟨space,grid,port_value ?_⟩
  obtain ⟨lo,hi⟩ := oracle_range ha grid
  have h : |oracle (buffer s d)| ≤ (d:ℤ) * 2^b + 1 :=
    abs_le.mpr ⟨by linarith [show (0:ℤ) ≤ d*2^b by positivity],hi⟩
  have hh : 2*((d:ℤ)*2^b+1) < ((2^w:ℕ):ℤ) := by exact_mod_cast fit
  linarith

end NormANN
