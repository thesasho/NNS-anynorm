import NormANN.Finish

namespace NormANN.Shape
variable (s : Shape)

/-- Charge both phases simultaneously, even their two copies of the retained
    prefix, as well as the entire addressable random image and 16 registers. -/
def allWords := s.space true + s.space false + randomWords s.n s.d s.k + 16

theorem address_height : s.bits ≤ height s.n * s.W := by
  have hb := s.scale.big
  have hp : 1 ≤ s.W := by omega
  have ht : 2*s.d*s.k ≤ s.W := by
    rw [mul_assoc]
    exact (Nat.mul_le_mul_right _ (by decide : 2 ≤ 2^30)).trans (base_le s.hd s.hk1).1
  have hx : s.widthBase ≤ 2^(Nat.clog 2 s.n + s.W) := by
    rw [widthBase,show 2*s.n*s.d*s.k = s.n*(2*s.d*s.k) by ring,pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (ht.trans Nat.lt_two_pow_self.le)
  apply ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hx).trans
  unfold height
  rw [Nat.succ_mul]
  have := Nat.le_mul_of_pos_right (4096*Nat.clog 2 s.n) hp
  omega

theorem words_per_copy : s.allWords ≤ s.n*copies s.n s.k*s.W^34 := by
  have hb := s.scale.big
  have hp : 0 < s.W := by omega
  have hn := s.hn
  have hc := s.copy_pos
  have h1 := Nat.le_mul_of_pos_right s.n hc
  have h2 := Nat.le_mul_of_pos_left (s.W^33) (Nat.mul_pos hn hc)
  have h3 := Nat.mul_le_mul_left (s.n*copies s.n s.k) (show 65536 ≤ s.W^33 from
    hb.trans (Nat.le_pow (by decide)))
  have ht : height s.n ≤ s.n*s.W := by
    have hl : Nat.clog 2 s.n ≤ s.n := (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le
    have hh := Nat.mul_le_mul_left s.n hb
    unfold height; omega
  have hr : randomWords s.n s.d s.k ≤ s.n*copies s.n s.k*s.W^33 := by
    refine (s.scale.rand.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ht))).trans ?_
    rw [show copies s.n s.k * (s.n*s.W*s.W^20) = s.n*copies s.n s.k*s.W^21 by ring]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by decide))
  have hk : s.keep ≤ s.n*copies s.n s.k*s.W^33 :=
    s.scale.keep.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by decide)))
  have hx := s.scratch_bound
  have ha := Nat.mul_le_mul_left (s.n*copies s.n s.k) (s.scale.absorb (i := 33))
  rw [mul_comm 16,← mul_assoc,show 33+1=34 by decide] at ha
  simp only [allWords,space,↓reduceIte,Bool.false_eq_true]
  omega

theorem bit_cost {C : ℕ} (hw : s.w ≤ s.B + C*s.bits) :
    s.allWords*s.w ≤ (s.B+C)*(s.n*s.work) := by
  have hp : 0 < s.W := by have := s.scale.big; omega
  have hx : s.w ≤ (s.B+C)*(height s.n*s.W) := by
    rw [add_mul]
    exact hw.trans (Nat.add_le_add (Nat.le_mul_of_pos_right _ (by have := s.bit_pos; have := s.address_height; omega))
      (Nat.mul_le_mul_left _ s.address_height))
  refine (Nat.mul_le_mul s.words_per_copy hx).trans ?_
  rw [show s.n*copies s.n s.k*s.W^34*((s.B+C)*(height s.n*s.W)) =
    (s.B+C)*(s.n*(s.rounds*s.W^35)) by unfold rounds; ring]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by decide : 35 ≤ 128))))

/-- At the standard width, counting bits preserves the exponent on n. -/
theorem bit_space {ε : ℝ} (he : 0 < ε) (hk : s.k = ⌈2/ε⌉₊)
    {C : ℕ} (hw : s.w ≤ s.B+C*s.bits) :
    ((s.allWords*s.w:ℕ):ℝ) ≤ (s.B+C:ℝ)*((s.n:ℝ)^(1+ε)*((2*s.d:ℝ)*s.k)^4096) := by
  have hn : 0 < (s.n:ℝ) := by exact_mod_cast s.hn
  have hb := Nat.cast_le (α := ℝ) |>.mpr (s.bit_cost hw)
  rw [Nat.cast_mul (s.B+C),Nat.cast_add,Nat.cast_mul s.n] at hb
  rw [Real.rpow_add hn,Real.rpow_one,mul_assoc (s.n:ℝ)]
  exact hb.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (s.work_bound he hk) hn.le) (by positivity))

open Asm


/-- Choose a concrete width for arbitrary positive coordinate precision. -/
noncomputable def standard {n d B : ℕ} (hn : 0 < n) (hd : 0 < d) (hB : 0 < B)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1) : Shape where
  n := n
  d := d
  k := ⌈2/ε⌉₊
  B := B
  w := max B (max buildProgram.code.size (max queryProgram.code.size
    (16384*Nat.clog 2 (2*n*d*⌈2/ε⌉₊))))
  hn := hn
  hd := hd
  hk := by
    have h : (1:ℝ) < 2/ε := (lt_div_iff₀ he).mpr (by linarith)
    have h' : (1:ℕ) < ⌈2/ε⌉₊ := Nat.lt_ceil.mpr (by simpa using h)
    omega
  hB := hB
  bw := le_max_left ..

private theorem sizing (B x y z w : ℕ) (hz : 0 < z)
    (h : w = max B (max x (max y (16384*z)))) :
    w ≤ B+(16384+x+y)*z ∧ 16384*z ≤ w ∧ x ≤ w ∧ y ≤ w := by
  have h1 := Nat.le_mul_of_pos_right (16384+x+y) hz
  have h2 := Nat.mul_le_mul_right z (show 16384 ≤ 16384+x+y by omega)
  omega

/-- The uniform programs with a chosen width, including a bit bound on the
    combined memory of both phases. No upper bound on B is required. -/
theorem standard_width {n d B : ℕ} (hn : 0 < n) (hd : 0 < d) (hB : 0 < B)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    let v := standard hn hd hB he he'
    let widthConstant := 16384 + buildProgram.code.size + queryProgram.code.size
    v.w ≤ B+widthConstant*v.bits ∧
    ((v.allWords*v.w:ℕ):ℝ) ≤ (B+widthConstant:ℝ)*((n:ℝ)^(1+ε)*((2*d:ℝ)*v.k)^4096) ∧
    1 ≤ oracleBits d v.k ∧ oracleBits d v.k ≤ 992*Nat.clog 2 (2*d*v.k) ∧
    v.Bounds v.budget ε (2^55) ∧
    ∀ (N : John d) (a : Tuple d → ℤ), Accurate N (oracleBits d v.k) a →
    ∀ P : Fin n → Tuple d, v.Legal P →
      v.Implements buildProgram queryProgram (oracleBits d v.k) v.budget N a P := by
  let v := standard hn hd hB he he'
  have hv : v.w = max B (max buildProgram.code.size (max queryProgram.code.size
      (16384*v.bits))) := rfl
  obtain ⟨hw,hr,pb,pq⟩ := sizing B buildProgram.code.size queryProgram.code.size v.bits v.w v.bit_pos hv
  exact ⟨hw,v.bit_space he rfl hw,v.precision.1,v.precision.2,v.bounds he he' rfl le_rfl,
    v.machines hr pb pq⟩

end NormANN.Shape
