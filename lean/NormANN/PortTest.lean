import NormANN.Machine
namespace NormANN
open WordRam

/-- A singleton at the origin. Register 0 points to the prepared grid vector,
    register 1 holds 2^b + 2. Incrementing the signed result handles -1 at zero. -/
def singleton : Program :=
  ⟨#[.halt, .add 0 (.reg 0) (.imm 1), .branch .le (.reg 0) (.reg 1) 5,
     .mov 0 (.imm 0), .halt, .mov 0 (.imm 1), .halt], [0]⟩

def singletonLimits (d : ℕ) : Limits := ⟨d,0,5,1⟩

theorem singleton_code (oracle : Tuple d → ℤ) (s : Machine w) (ρ : RandomMemory w)
    (pc : s.pc = 0) (h : PortOK b oracle s d) :
    ∃ t, Exec singleton oracle ρ b d (singletonLimits d) s t 5 1 ∧
      t.regs 0 = (if (BitVec.ofInt w (oracle (buffer s d)) + word w 1).toNat ≤
        (s.regs 1).toNat then word w 1 else word w 0) := by
  let x := BitVec.ofInt w (oracle (buffer s d))
  let a := s.put 0 x
  let y := x + word w 1
  let f := a.put 0 y
  have t₀ : tick singleton oracle ρ s = .next a none := by
    unfold tick; rw [pc]; rfl
  have t₁ : tick singleton oracle ρ a = .next f none := by
    rcases s with ⟨pc',r,m⟩
    simp only at pc
    subst pc'
    rfl
  have t₂ : tick singleton oracle ρ f =
      .next { f with pc := if y.toNat ≤ (s.regs 1).toNat then 5 else 3 } none := by
    rcases s with ⟨pc',r,m⟩
    simp only at pc
    subst pc'
    change StepResult.next { f with pc := if decide (y.toNat ≤ (r 1).toNat) then 5 else 3 } none = _
    simp
  have ha : isPort singleton a.pc = false := by simp [a, State.put, pc, isPort, singleton]
  have hf : isPort singleton f.pc = false := by simp [f, a, State.put, pc, isPort, singleton]
  have hp : isPort singleton s.pc = true := by rw [pc]; rfl
  by_cases br : y.toNat ≤ (s.regs 1).toNat
  · rw [if_pos br] at t₂
    let g := { f with pc := 5 }
    refine ⟨g.put 0 (word w 1), ?_, ?_⟩
    · have t₃ : tick singleton oracle ρ g = .next (g.put 0 (word w 1)) none := rfl
      have he := Exec.next (l := singletonLimits d) (protectedWords := d) t₀ (by trivial)
        (fun _ => h) (Exec.next t₁ (by trivial) (by simp [ha]) (Exec.next t₂ (by trivial)
        (by simp [hf]) (Exec.next t₃ (by trivial) (by simp [isPort,singleton]) (Exec.halt (by rfl)))))
      simpa [ha,hf,hp,show isPort singleton g.pc = false from rfl] using he
    · rw [if_pos br]; rfl
  · rw [if_neg br] at t₂
    let g := { f with pc := 3 }
    refine ⟨g.put 0 (word w 0), ?_, ?_⟩
    · have t₃ : tick singleton oracle ρ g = .next (g.put 0 (word w 0)) none := rfl
      have he := Exec.next (l := singletonLimits d) (protectedWords := d) t₀ (by trivial)
        (fun _ => h) (Exec.next t₁ (by trivial) (by simp [ha]) (Exec.next t₂ (by trivial)
        (by simp [hf]) (Exec.next t₃ (by trivial) (by simp [isPort,singleton]) (Exec.halt (by rfl)))))
      simpa [ha,hf,hp,show isPort singleton g.pc = false from rfl] using he
    · rw [if_neg br]; rfl


theorem singleton_correct {N : John d} {a : Tuple d → ℤ} (ha : Accurate N b a)
    (s : Machine w) (ρ : RandomMemory w) (pc : s.pc = 0) (base : s.regs 0 = 0)
    (threshold : (s.regs 1).toNat = 2^b+2)
    (grid : InBox b (buffer s d))
    (fit : 2 * (d * 2^b + 1) < 2^w) :
    ∃ t, Runs singleton a ρ b d (singletonLimits d) s t ∧
      (t.regs 0 = 0 ∨ t.regs 0 = word w 1) ∧
      (N (decode b (buffer s d)) ≤ 1 → t.regs 0 = word w 1) ∧
      (t.regs 0 = word w 1 → N (decode b (buffer s d)) ≤ 3) ∧ t.mem = s.mem := by
  have port := checked_port (l := singletonLimits d) ha (s := s)
    (by simp [base, singletonLimits]) grid fit
  obtain ⟨t,run,result⟩ := singleton_code a s ρ pc port
  let z := buffer s d
  have shift : (BitVec.ofInt w (a z) + word w 1).toNat = (a z + 1).toNat := by
    have h1 : word w 1 = BitVec.ofInt w 1 := by
      simp [word]
    rw [h1, ← BitVec.ofInt_add, BitVec.toNat_ofInt]
    obtain ⟨lo,hi⟩ := oracle_range ha grid
    have h : 2*((d:ℤ)*2^b+1) < ((2^w:ℕ):ℤ) := by exact_mod_cast fit
    rw [Int.emod_eq_of_lt (by unfold z; omega) (by unfold z; omega)]
  rw [threshold, shift] at result
  have frame : t.mem = s.mem := by
    funext i
    exact run.frame i (lt_or_ge _ _)
  have hp : (0:ℝ) < 2^b := by positivity
  have val : N (decode b z) = (2^b:ℝ)⁻¹ * N (vec z) := by
    rw [decode, N.smul, abs_of_pos (by positivity)]
  have h3 : (1:ℝ) ≤ 2^b := one_le_pow₀ (by norm_num)
  obtain ⟨lo,hi⟩ := abs_le.mp (ha z grid)
  have h01 : (0 : Word w) ≠ word w 1 := by
    intro e
    have hw : 1 < modulus w := by unfold modulus; omega
    have hh := congrArg BitVec.toNat e
    rw [word_toNat_of_lt hw] at hh
    simp at hh
  refine ⟨t, ⟨5,1,run,le_rfl,le_rfl⟩, ?_, ?_, ?_, frame⟩
  · rw [result]; split <;> simp [word]
  · change N (decode b z) ≤ 1 → _
    rw [val, inv_mul_le_iff₀ hp]
    intro hn
    have hh : (a z:ℝ) ≤ 2^b + 1 := by linarith
    have he : a z ≤ ((2^b : ℕ) : ℤ) + 1 := by exact_mod_cast hh
    rw [result, if_pos (by omega)]
  · change _ → N (decode b z) ≤ 3
    rw [result, val, inv_mul_le_iff₀ hp]
    split
    · intro _
      have he : a z ≤ ((2^b : ℕ) : ℤ) + 1 := by omega
      have hh : (a z:ℝ) ≤ 2^b + 1 := by exact_mod_cast he
      linarith
    · intro hh
      exact False.elim (h01 (by simpa [word] using hh))


end NormANN
