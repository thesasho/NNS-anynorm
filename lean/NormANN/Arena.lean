import NormANN.Polynomial
namespace NormANN
open WordRam

/- Consecutive regions. A build stack frame has room for the suspended
    interval, depth, branch, output cursor and the address of a pending skip. -/
namespace Shape
variable (s : Shape)

def inputWords := 4*s.d*s.n
def keep := retained s.n s.d s.k
def W := base s.d s.k
def scratch := s.W^32
def rounds := copies s.n s.k * height s.n
def work := s.rounds*s.W^128

def workspace (build : Bool) : Fin 7 → Region
  | 0 => ⟨0,s.inputWords⟩
  | 1 => ⟨s.inputWords,s.keep-s.inputWords⟩
  | 2 => ⟨s.keep,if build then s.n else 4*s.d⟩
  | 3 => ⟨s.keep+(if build then s.n else 4*s.d),if build then s.n else 0⟩
  | 4 => ⟨s.keep+(if build then 2*s.n else 4*s.d),if build then 16*s.n else 0⟩
  | 5 => ⟨s.keep+(if build then 18*s.n else 4*s.d),s.d⟩
  | 6 => ⟨s.keep+(if build then 18*s.n else 4*s.d)+s.d,s.scratch⟩

def space (build : Bool) := s.keep+(if build then 18*s.n else 4*s.d)+s.d+s.scratch

def budget : Budget :=
  ⟨⟨s.space true,randomWords s.n s.d s.k,s.n*s.work,s.n*s.work⟩,
   s.keep,⟨s.space false,0,s.work,s.work⟩⟩

theorem prefix_size : s.inputWords ≤ s.keep := Nat.le_add_right _ _

theorem partition (b : Bool) :
    (s.workspace b 0).base = 0 ∧
    (∀ i : Fin 6, (s.workspace b i.castSucc).base + (s.workspace b i.castSucc).size =
      (s.workspace b i.succ).base) ∧
    (s.workspace b 6).base + (s.workspace b 6).size = s.space b := by
  have := s.prefix_size
  refine ⟨rfl,?_,rfl⟩
  intro i
  cases b <;> fin_cases i <;> simp [workspace] <;> omega

theorem segments (b : Bool) (i j : Fin 7) (ij : i < j) :
    (s.workspace b i).base + (s.workspace b i).size ≤ (s.workspace b j).base := by
  induction j using Fin.induction with
  | zero => omega
  | succ j ih =>
    rw [← (s.partition b).2.1 j]
    by_cases h : i = j.castSucc
    · rw [h]
    · exact (ih (by simp only [Fin.lt_def,Fin.ext_iff,Fin.val_succ,Fin.coe_castSucc] at *; omega)).trans (Nat.le_add_right _ _)

theorem safe (b : Bool) (fit : s.space b < 2^s.w) (i : Fin 7) :
    (s.workspace b i).Fits s.w := by
  rw [← (s.partition b).2.2] at fit
  by_cases h : i = 6
  · subst i; exact fit
  · exact (s.segments b i 6 (by omega)).trans_lt ((Nat.le_add_right _ _).trans_lt fit)

theorem scale : Scale s.d s.k s.W := scale_base s.hd (by have := s.hk; omega)

theorem copy_pos : 0 < copies s.n s.k := by unfold copies repeatUnits; positivity
theorem round_pos : 0 < s.rounds := Nat.mul_pos s.copy_pos (by unfold height; omega)

theorem retain_bound : s.keep ≤ s.n*s.rounds*s.W^20 := by
  refine s.scale.keep.trans ?_
  unfold rounds
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by unfold height; omega)))

theorem tree_bound : treeWords s.n s.d s.k ≤ s.keep :=
  le_trans (Nat.le_mul_of_pos_right _ s.copy_pos) (Nat.le_add_left _ _)

theorem rand_bound : randomWords s.n s.d s.k ≤ s.n*s.work := by
  refine s.scale.rand.trans ?_
  rw [← Nat.mul_assoc]
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ s.hn)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by have := s.scale.big; omega) (by decide))

theorem scratch_bound : 5*s.d+s.scratch ≤ s.W^33 := by
  have h := s.scale.dim
  have h' : s.W ≤ s.W^32 := Nat.le_pow (by decide)
  have ha : 16*s.W^32 ≤ s.W^33 := s.scale.absorb (i := 32)
  unfold scratch; omega

theorem space_bound (b : Bool) : s.space b ≤ s.n*s.work := by
  have hb := s.scale.big
  have hp : 0 < s.W := by omega
  have hn := s.hn
  have hr := s.round_pos
  have hs : s.n ≤ s.n*s.rounds := Nat.le_mul_of_pos_right _ hr
  have ha : 16*s.W^33 ≤ s.W^34 := s.scale.absorb (i := 33)
  have h1 := Nat.mul_le_mul_left (s.n*s.rounds) ha
  have h2 := Nat.mul_le_mul_left (s.n*s.rounds)
    (Nat.pow_le_pow_right hp (by decide : 20 ≤ 33))
  have h3 := Nat.mul_le_mul_left (s.n*s.rounds) (show 65536 ≤ s.W^33 from
    hb.trans (Nat.le_pow (by decide)))
  have h4 := Nat.le_mul_of_pos_left (s.W^33) (Nat.mul_pos hn hr)
  unfold work
  rw [← Nat.mul_assoc]
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by decide : 34 ≤ 128)))
  have := s.scratch_bound
  have := s.retain_bound
  unfold space
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
    linarith [Nat.zero_le s.d]

end Shape
end NormANN
