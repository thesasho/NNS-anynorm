import WordRam.Properties
import WordRam.Regions
import Probability.Finite

/-! Transfer finite block coordinates to independent uniform laws. History may
be any function of earlier coordinates; no assumption of unequal sampled values
is made. The complete immutable random memory is sampled just once. -/
namespace WordRam

noncomputable section
def wordEquivFin (w : Nat) : Word w ≃ Fin (modulus w) where
  toFun := BitVec.toFin
  invFun := BitVec.ofFin
  left_inv _ := rfl
  right_inv _ := rfl

instance wordFintype (w : Nat) : Fintype (Word w) :=
  Fintype.ofEquiv (Fin (modulus w)) (wordEquivFin w).symm
end

namespace RandomBlocks
noncomputable section
open scoped Classical

variable {w : Nat} {I : Type*} [Fintype I]

def cells (addresses : I → Addr w) : Finset (Addr w) := Finset.univ.image addresses

/-- All selected coordinates and the untouched complement determine a unique
complete memory image. This is a mathematical bijection, never a runtime sampler. -/
def coordinatesEquiv (addresses : I → Addr w) (hinj : Function.Injective addresses) :
    RandomMemory w ≃ ((I → Word w) × ({a : Addr w // a ∉ cells addresses} → Word w)) where
  toFun rho := (fun i => rho (addresses i), fun a => rho a.val)
  invFun p a := if h : ∃ i, addresses i = a then p.1 (Classical.choose h)
    else p.2 ⟨a, by simpa [cells] using h⟩
  left_inv rho := by
    funext a
    dsimp only
    split
    · rename_i h
      rw [Classical.choose_spec h]
    · rfl
  right_inv p := by
    apply Prod.ext
    · funext i
      dsimp only
      split
      · rename_i h
        rw [hinj (Classical.choose_spec h)]
      · rename_i h
        exact False.elim (h ⟨i, rfl⟩)
    · funext a
      dsimp only
      split
      · rename_i h
        exact False.elim (a.property (by simpa [cells] using h))
      · rfl

/-- Any observation of distinct coordinates has exactly the uniform tuple law. -/
theorem mean_coordinates (addresses : I → Addr w) (hinj : Function.Injective addresses)
    (f : (I → Word w) → ℝ) :
    FiniteProbability.mean (fun rho : RandomMemory w => f (fun i => rho (addresses i))) =
      FiniteProbability.mean f := by
  have h := FiniteProbability.mean_equiv (coordinatesEquiv addresses hinj) (fun p => f p.1)
  rw [FiniteProbability.mean_prod] at h
  simpa only [coordinatesEquiv, Equiv.coe_fn_mk, FiniteProbability.mean_const] using h

end

/-- A fitting block has distinct word addresses; no arithmetic endpoint wraps. -/
def address (w base : Nat) (i : Fin n) : Addr w := word w (base+i.val)

theorem address_injective (hf : base+n < modulus w) :
    Function.Injective (address w base (n := n)) := by
  intro i j he
  have he' := congrArg BitVec.toNat he
  simp only [address, word_toNat_of_lt (by have := i.isLt; omega : base+i.val < modulus w),
    word_toNat_of_lt (by have := j.isLt; omega : base+j.val < modulus w)] at he'
  apply Fin.ext
  omega

end RandomBlocks
end WordRam
