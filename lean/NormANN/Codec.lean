import NormANN.Forest
namespace NormANN
open WordRam FiniteProbability
noncomputable section

/-- A lossless split into the sampled value and the unused random bits. -/
structure Codec (w : ℕ) (A : Type) (size : ℕ) where
  spare : Type
  fin : Fintype spare
  inhabited : Nonempty spare
  split : (Fin size → Word w) ≃ A × spare

attribute [instance] Codec.fin Codec.inhabited

namespace Codec
variable {A B : Type} (c : Codec w A m)

def read (mem : ℕ → Word w) (base : ℕ) : A :=
  (c.split (fun i => mem (base+i.val))).1

def raw (mem : DataMemory w) (i : ℕ) := mem (word w i)
def get (mem : DataMemory w) (base : ℕ) := c.read (raw mem) base

theorem agrees {x y : DataMemory w} {off : ℕ} (h : ∀ a : ℕ, off ≤ a → a < off+m →
    x (word w a) = y (word w a)) : c.get x off = c.get y off := by
  unfold get read raw
  congr 2
  funext i
  exact h _ (by omega) (by omega)

theorem uniform [Fintype A] (h : b+m < 2^w) (f : A → ℝ) :
    FiniteProbability.mean (fun ρ : RandomMemory w => f (c.get ρ b)) = FiniteProbability.mean f := by
  let addresses : Fin m → Addr w := RandomBlocks.address w b
  have he := RandomBlocks.mean_coordinates addresses
    (RandomBlocks.address_injective h) (fun u => f (c.split u).1)
  refine he.trans ?_
  let : DecidableEq (Fin m) := Classical.decEq _
  have h' := mean_equiv c.split (fun u => f u.1)
  rw [mean_prod] at h'
  simpa only [mean_const] using! h'

def single (hw : k ≤ w) : Codec w (Fin (2^k)) 1 where
  spare := Fin (2^(w-k))
  fin := inferInstance
  inhabited := inferInstance
  split :=
    let e : Word w ≃ Fin (2^w) := ⟨BitVec.toFin,BitVec.ofFin,fun _ => rfl,fun _ => rfl⟩
    let he : 2^w = (2:ℕ)^(w-k)*2^k := by rw [← pow_add,Nat.sub_add_cancel hw]
    (Equiv.funUnique (Fin 1) (Word w)).trans (e.trans
      ((finCongr he).trans (finProdFinEquiv.symm.trans (Equiv.prodComm _ _))))

theorem single_read (hw : k ≤ w) (mem : ℕ → Word w) (b : ℕ) :
    ((single hw).read mem b).val = (mem b).toNat % 2^k := rfl

def pair (d : Codec w B n) : Codec w (A × B) (m+n) where
  spare := c.spare × d.spare
  fin := inferInstance
  inhabited := inferInstance
  split :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl (Word w))).trans
    ((Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) _).trans
    ((Equiv.prodCongr c.split d.split).trans (Equiv.prodProdProdComm _ _ _ _)))

theorem pair_read (d : Codec w B n) (mem : ℕ → Word w) (b : ℕ) :
    (c.pair d).read mem b = (c.read mem b,d.read mem (b+m)) := by
  change (c.read mem b,(d.split (fun i => mem (b+(m+i.val)))).1) = _
  simp only [read,add_assoc]

def array {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ Fin n) :
    Codec w (I → A) (n*m) where
  spare := I → c.spare
  fin := inferInstance
  inhabited := inferInstance
  split :=
    let s : I × Fin m ≃ Fin (n*m) := (Equiv.prodCongr e (Equiv.refl _)).trans finProdFinEquiv
    (Equiv.arrowCongr s.symm (Equiv.refl (Word w))).trans
    ((Equiv.curry I (Fin m) _).trans
    ((Equiv.arrowCongr (Equiv.refl I) c.split).trans (Equiv.arrowProdEquivProdArrow _ _ _)))

theorem array_read {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ Fin n)
    (mem : ℕ → Word w) (b : ℕ) (i : I) :
    (c.array e).read mem b i = c.read mem (b + m*(e i).val) := by
  change (c.split (fun j => mem (b+(finProdFinEquiv (e i,j)).val))).1 = _
  simp only [finProdFinEquiv_apply_val,read,add_assoc]
  congr 2
  funext j; congr 1; omega

def many (n : ℕ) := c.array (Equiv.refl (Fin n))
def cast (h : m = n) : Codec w A n := h ▸ c
def rename (e : A ≃ B) : Codec w B m where
  spare := c.spare
  fin := c.fin
  inhabited := c.inhabited
  split := c.split.trans (Equiv.prodCongr e (Equiv.refl _))

end Codec
end
end NormANN
