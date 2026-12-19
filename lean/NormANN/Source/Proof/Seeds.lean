import NormANN.Source.Proof.Solve
import NormANN.Source.Proof.Parity

namespace NormANN.Source.Solver
open WordRam RamLang Port Arithmetic Wide Objective
open Distance (PointAt Coords Params)

set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

def span (d u : Nat) := rounds u * stride d u
def thresholds (d u b : Nat) := b+levels d*span d u
abbrev Thresholds (d u : Nat) := Fin (levels d) → Cuts d u

structure Seed (p : Nat) (m : DataMemory w) (b u : Nat) (ω : (config u).Seed d)
    (r : Thresholds d u) : Prop where
  tape : ∀ i, Tape p m (b+span d u*i.val) u (ω i)
  cuts : ∀ i, CutsAt p m (thresholds d u b+d*i.val) u (r i)
  size : thresholds d u b + levels d*d ≤ p-4*d

variable {c : Context d w} {p x y free u level draw : Nat} {m t : DataMemory w}
    {X Y : Coords d w} {a : Digits w}
variable {v g acc : SmallVec w d} {z : Tuple d} {N : John d} {V : Tuple d × ℤ}

variable {S : Setup d} {ω : (config u).Seed d} {r : Thresholds d u} {b : Nat}

theorem sample_size (d k : Nat) :
    sampleWords d k = levels d * span d (digits d k) + levels d*d := by
  simp [sampleWords,span,rounds,stride,base]

theorem seed_read (hw : 10*digits d S.k ≤ w) {coins : S.Coins}
    (bound : b+sampleWords d S.k ≤ p-4*d) (he : (S.sampleCodec hw).get m b = coins) :
    Seed p m b (digits d S.k) coins.1 (fun i j => coins.2 (i,j)) := by
  let u := digits d S.k
  rw [sample_size,←Nat.add_assoc] at bound
  have eq := S.sample_read hw (Codec.raw m) b
  dsimp only at eq
  unfold Codec.get at he
  rw [he] at eq
  refine ⟨?_,?_,bound⟩
  · intro i t j
    constructor
    · have hi := Nat.mul_le_mul_left (span d u) i.isLt
      have ht := Nat.mul_le_mul_left (stride d u) t.isLt
      have hj := Nat.mul_le_mul_left d j.isLt
      rw [Nat.mul_succ,mul_comm _ (levels d)] at hi
      rw [Nat.mul_succ] at ht hj
      change stride d u*t.val+stride d u ≤ stride d u*rounds u at ht
      rw [mul_comm _ (rounds u)] at ht
      change d*j.val+d ≤ d*(20*u) at hj
      rw [mul_comm _ (20*u)] at hj
      change _ ≤ stride d u at hj
      change _ ≤ span d u at ht
      change b+span d u*i.val+stride d u*t.val+d*j.val+d ≤ _
      unfold u at *
      omega
    · exact fun k => (eq.1 i t j k).symm
  · intro i
    constructor
    · have hi := Nat.mul_le_mul_left d i.isLt
      rw [Nat.mul_succ,mul_comm d (levels d)] at hi
      unfold thresholds
      omega
    · intro j
      have read := (eq.2 (i,j)).symm
      change (m (word w (thresholds d u b+(j.val+d*i.val)))).toNat % ((2^u)^4) = _ at read
      rw [show thresholds d u b+(j.val+d*i.val) = thresholds d u b+d*i.val+j.val by omega] at read
      exact read

theorem Seed.after (h : Seed p m b u ω r) (keep : Keeps m t (fixed p d)) (fit : p ≤ modulus w) :
    Seed p t b u ω r := by
  refine ⟨fun i => (h.tape i).after keep fit,fun i => ⟨(h.cuts i).below,?_⟩,h.size⟩
  intro j
  have := (h.cuts i).below
  rw [keep _ (by omega) (by unfold fixed; omega),(h.cuts i).get]

theorem Seed.levels_fit (h : Seed p m b u ω r) (arena : Arena c p) : levels d < modulus w := by
  have := arena.fit
  have := arena.dim
  have := h.size
  have := Nat.le_mul_of_pos_right (levels d) arena.dim
  omega

end NormANN.Source.Solver
