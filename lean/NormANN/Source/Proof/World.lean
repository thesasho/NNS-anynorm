import NormANN.Source.Proof.Public
import NormANN.Source.Proof.Records

namespace NormANN.Source.Adapter
open WordRam Port Sizing

variable {s : Shape} {a : Tuple s.d → ℤ} {N : John s.d} {P : Fin s.n → Tuple s.d}
    {m : DataMemory s.w} {space : Nat}

def world (program : Port.Program) (build : Bool) (space : Nat) (hs : s.Room)
    (a : Tuple s.d → ℤ) (ρ : RandomMemory s.w) : Context s.d s.w :=
  ⟨program,env s build space hs a ρ (oracleBits s.d s.k),protect s build,limits s build⟩

theorem arena (program : Port.Program) (build : Bool) (bound : space ≤ 65536) (hs : s.Room)
    (a : Tuple s.d → ℤ) (ρ : RandomMemory s.w) :
    Arena (world program build space hs a ρ) (context s build) := by
  have cap : context s build+256 ≤ s.space build :=
    (Nat.le_add_right _ space).trans (capacity s build space bound)
  refine ⟨cap.trans (fits s build hs).le,?_,le_rfl,?_,cap,s.hd⟩
  · rw [←words] at cap
    exact cap
  · change protect s build + 4*s.d ≤ context s build
    cases build <;> simp [protect,context,vectors]

theorem records (program : Port.Program) (build : Bool) (bound : space ≤ 65536)
    (hs : s.Room) (ha : Accurate N (oracleBits s.d s.k) a) (hp : s.Legal P)
    (ρ : RandomMemory s.w) (ready : Ready s (context s build) m) (loaded : s.Loaded m P) :
    Records (world program build space hs a ρ) (context s build) (s.setup a) N P m := by
  have keep : s.keep ≤ context s build - 4*s.d := by unfold context vectors; omega
  refine ⟨⟨arena program build bound hs a ρ,⟨s.hd,s.hk1,ha⟩,Wide.cap_shape s hs,rfl,rfl,s.bw⟩,
    Distance.params ready,ready.derived ⟨1,by simp [fields]⟩,ready.derived ⟨6,by simp [fields]⟩,
    hp,fun i => ⟨?_,loaded i⟩,keep⟩
  have lim := Nat.mul_le_mul_left (4*s.d) i.isLt
  rw [Nat.mul_succ] at lim
  exact lim.trans (s.prefix_size.trans keep)

theorem copies_fit (s : Shape) (hs : s.Room) : copies s.n s.k < modulus s.w := by
  have ht : 0 < treeWords s.n s.d s.k := by
    unfold treeWords stride
    have := s.hn
    positivity
  exact (Nat.le_mul_of_pos_left _ ht).trans_lt
    ((Nat.le_add_left _ _).trans_lt (s.room_facts hs).2.2.2.2.1)

theorem n_fit (s : Shape) (hs : s.Room) : s.n < modulus s.w := by
  have := s.hd
  have low : s.n ≤ 4*s.d*s.n := Nat.le_mul_of_pos_left _ (by omega)
  exact (low.trans s.prefix_size).trans_lt (s.room_facts hs).2.2.2.2.1

/-- Both adapters pay for sizing once. The logarithmic count fits in
    the per-forest factor, independently of the representation width. -/
theorem startup_bound (s : Shape) : Sizing.work s + 1000 ≤ s.rounds*s.W^4 := by
  have big := s.scale.big
  have r := s.round_pos
  have hlog : Nat.clog 2 s.n ≤ s.rounds :=
    le_trans (show _ ≤ height s.n by unfold height; omega)
      (Nat.le_mul_of_pos_left _ s.copy_pos)
  have hk : s.k ≤ s.W := by have := s.scale.par; omega
  have hw : s.d*s.k ≤ s.W^2 := by rw [sq]; exact Nat.mul_le_mul s.scale.dim_le hk
  have sqbig : 65536 ≤ s.W^2 := big.trans (Nat.le_pow (by decide))
  have ha := Nat.le_mul_of_pos_left (s.W^2) r
  have hb := Nat.le_mul_of_pos_right s.rounds (by omega : 0 < s.W^2)
  have last := Nat.mul_le_mul_right (s.rounds*s.W^2) sqbig
  rw [show s.W^2*(s.rounds*s.W^2) = s.rounds*s.W^4 by ring] at last
  unfold Sizing.work
  omega

end NormANN.Source.Adapter
