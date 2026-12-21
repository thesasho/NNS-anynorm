import NormANN.Source.Proof.Scalar

namespace NormANN.Source.Objective
open WordRam RamLang Port Arithmetic Wide
open Distance (PointAt Coords Params tempLive)

set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

/-- Every trial reads a block of d stored words. Spare high bits are unrestricted. -/
structure DrawAt (p : Nat) (m : DataMemory w) (b u : Nat) (j : (config u).Draw d) : Prop where
  below : b+d ≤ p-4*d
  get : ∀ i : Fin d, (m (word w (b+i.val))).toNat % (config u).P = (j i).val

def VectorAt (m : DataMemory w) (b : Nat) (v : SmallVec w d) :=
  ∀ i : Fin d, m (word w (b+i.val)) = v i

def sample (v : SmallVec w d) (axis : Nat) (delta : Word w) : SmallVec w d :=
  fun i => if i.val = axis then v i + delta else v i

theorem center (v : SmallVec w d) : sample v d 0 = v := by
  funext i
  simp [sample,ne_of_lt i.isLt]

theorem neighbor (v : SmallVec w d) (axis : Fin d) (delta : Word w) :
    sample v axis.val delta = bump v axis delta := by
  funext i
  simp [sample,bump,Fin.ext_iff]
  split <;> simp

variable {c : Context d w} {p x y free u level draw : Nat} {m t : DataMemory w}
    {X Y : Coords d w} {a : Digits w}

variable {v : SmallVec w d} {j : (config u).Draw d} {P : Nat → Prop}

theorem DrawAt.after (h : DrawAt p m draw u j) (keep : Keeps m t P)
    (sep : ∀ i, i < p-4*d → P i) (fit : p ≤ modulus w) : DrawAt p t draw u j := by
  have := h.below
  exact ⟨h.below,fun i => by rw [keep _ (by omega) (sep _ (by omega)),h.get]⟩

theorem VectorAt.after (h : VectorAt m x v) (keep : Keeps m t P)
    (sep : ∀ i, x ≤ i → i < x+d → P i) (fit : x+d ≤ modulus w) : VectorAt t x v :=
  fun i => (keep _ (by omega) (sep _ (by omega) (by omega))).trans (h i)

theorem DrawAt.mask (h : DrawAt p m draw u j) (cap : Cap w u) (i : Fin d) :
    unsignedMod (m (word w (draw+i.val))) (factor (word w w) u 10) = word w (j i).val := by
  have := cap.bits
  have he : factor (word w w) u 10 = word w ((config u).P) := by
    rw [factor,power_eq (by omega)]
    change word w (2^(10*u)) = word w ((2^u)^10)
    rw [← pow_mul,mul_comm 10]
  have hp : (config u).P < modulus w := by
    change (2^u)^10 < 2^w
    rw [← pow_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  rw [he,unsignedMod,word_toNat_of_lt hp,h.get]

theorem sample_run (lib : Library c.p) (h : Arena c p) (room : 8 ≤ free)
    (cap : Cap w u) (hv : VectorAt m (p-4*d) v) (hj : DrawAt p m draw u j)
    (i : Fin d) (ha : axis ≤ d) (delta : Word w) :
    Returns c free sampleAt [word w (p-4*d),word w draw,word w i.val,word w w,word w u,
      word w axis,delta] m (sample (perturbWords (word w w) u v j) axis delta i) m 220 8 := by
  have := hj.below
  have := h.protect
  have hf := h.dimFit
  have eq : (word w i.val == word w axis) = true ↔ i.val = axis :=
    beq_iff_eq.trans (word_eq_iff_of_lt (by omega) (by omega))
  by_cases same : i.val = axis
  all_goals
    apply Run.weaken
    · run_math (word_add _ _)
      run_read (h.read (x := draw+i.val) (by omega)) eqn rfl
      run_math (word_mul _ _)
      invoke_fn lib.power from_lib lib with_frame 8 using (power_run _ _)
      run_math (hj.mask cap i)
      run_math (word_add _ _)
      run_read (h.read (x := p-4*d+i.val) (by omega)) eqn (hv i)
      run_math (word_mul _ _)
      invoke_fn lib.power from_lib lib with_frame 8 using (power_run _ _)
      iterate 4 run_pure
      apply Run.seq
      · first
        | apply Run.branchTrue
          · exact congrArg Except.ok (eq.mpr same)
          exact Run.pure (.primitive (event := none) rfl)
        | apply Run.branchFalse
          · exact congrArg Except.ok (Bool.eq_false_iff.mpr (mt eq.mp same))
          exact Run.pure .skip
      simp only [sample,same,ite_true,ite_false]
      exact Run.pure (.ret rfl)
    all_goals decide

end NormANN.Source.Objective
