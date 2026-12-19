import NormANN.Source.Compiler.Launch
import NormANN.Source.Proof.Context

namespace NormANN.Source.Adapter
open WordRam Port

/-- Four d-word vectors (the fourth is the norm buffer), followed by
    context, scalar and wide scratch, then the permanent stack. -/
def vectors (s : Shape) (build : Bool) := s.keep + if build then 18*s.n else 4*s.d
def context (s : Shape) (build : Bool) := vectors s build + 4*s.d
def stackOffset := 256
def stack (s : Shape) (build : Bool) (space : Nat) : Region := ⟨context s build+stackOffset,space⟩
def temp (s : Shape) : Region := ⟨s.inputWords+14,65⟩

def region (s : Shape) (build : Bool) (space : Nat) : Fin 7 → Region
  | 0 => ⟨vectors s build, s.d⟩
  | 1 => ⟨vectors s build+s.d, s.d⟩
  | 2 => ⟨vectors s build+2*s.d, s.d⟩
  | 3 => ⟨vectors s build+3*s.d, s.d⟩
  | 4 => ⟨context s build, 14⟩
  | 5 => ⟨context s build+14, stackOffset-14⟩
  | 6 => stack s build space

variable (s : Shape) (build : Bool) (space : Nat)

theorem partition (i : Fin 6) :
    (region s build space i.castSucc).base + (region s build space i.castSucc).size =
      (region s build space i.succ).base := by
  fin_cases i <;> simp [region,stack,context,stackOffset] <;> omega

theorem disjoint (i j : Fin 7) (h : i < j) :
    (region s build space i).base + (region s build space i).size ≤
      (region s build space j).base := by
  induction j using Fin.induction with
  | zero => omega
  | succ j ih =>
    rw [← partition]
    by_cases eq : i = j.castSucc
    · exact le_of_eq (by rw [eq])
    exact le_trans (ih (by simp only [Fin.lt_def,Fin.ext_iff,Fin.val_succ,Fin.coe_castSucc] at *; omega)) (Nat.le_add_right ..)

theorem fits (hs : s.Room) : s.space build < modulus s.w :=
  (s.space_bound build).trans_lt (s.envelope.trans_lt (s.addresses hs))

theorem capacity (h : space ≤ 65536) :
    (stack s build space).base+(stack s build space).size ≤ s.space build := by
  have big := s.scale.big
  have dim := s.scale.dim
  have grow : 4*s.W ≤ s.scratch := by
    calc
      _ ≤ s.W*s.W := Nat.mul_le_mul_right _ (by omega)
      _ = s.W^2 := (sq _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 32)
  simp only [stack,stackOffset,context,vectors,Shape.space]
  omega

theorem region_fit (h : space ≤ 65536) (hs : s.Room) (i : Fin 7) :
    (region s build space i).Fits s.w := by
  apply Nat.lt_of_le_of_lt _ (fits s build hs)
  rcases lt_or_eq_of_le (show i ≤ 6 by omega) with lt|rfl
  · exact (disjoint s build space i 6 lt).trans
      ((Nat.le_add_right _ _).trans (capacity s build space h))
  · exact capacity s build space h

theorem temp_before : (temp s).base+(temp s).size ≤ context s true := by
  have hsample : 1 ≤ sampleWords s.d s.k := by
    unfold sampleWords levels base digits
    have := s.hd
    apply le_trans _ (Nat.le_add_left _ _)
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hc : 7 ≤ copies s.n s.k := by
    unfold copies repeatUnits
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have gap : 80 ≤ treeWords s.n s.d s.k * copies s.n s.k := by
    have ht : 16 ≤ treeWords s.n s.d s.k := by
      exact Nat.mul_le_mul (show 4 ≤ stride s.d s.k by unfold stride; omega)
        (show 4 ≤ 4*s.n by have := s.hn; omega)
    exact (by decide : 80 ≤ 16*7).trans (Nat.mul_le_mul ht hc)
  simp only [temp,context,vectors,if_true,Shape.inputWords,Shape.keep,retained,root]
  omega

def limits (s : Shape) (build : Bool) := if build then s.budget.build else s.budget.query
def protect (s : Shape) (build : Bool) := if build then 0 else s.keep

theorem words : (limits s build).words = s.space build := by cases build <;> rfl

def env (hs : s.Room) (oracle : Tuple s.d → ℤ) (ρ : RandomMemory s.w) (b : Nat) : Port.Env s.d s.w :=
  ⟨oracle,ρ,b,s.space build,stack s build space,(fits s build hs).le⟩

theorem reservation (hs : s.Room) (oracle : Tuple s.d → ℤ) (ρ : RandomMemory s.w) (b : Nat)
    (h : space ≤ 65536) :
    Reservation (env s build space hs oracle ρ b) (protect s build) (limits s build)
      (context s build) stackOffset space := by
  refine ⟨rfl,(words s build).symm,?_,capacity s build space h,(capacity s build space h).trans_lt
    (fits s build hs)⟩
  cases build <;> simp [protect,env,stack,context,vectors]; omega

end NormANN.Source.Adapter
