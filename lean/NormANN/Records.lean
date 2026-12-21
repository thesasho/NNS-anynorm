import NormANN.Storage
namespace NormANN
open WordRam

def stride (d k : ℕ) := 3+sampleWords d k
def treeWords (n d k : ℕ) := stride d k*(4*n)
def root (n d k i : ℕ) := 4*d*n + treeWords n d k*i
def retained (n d k : ℕ) := root n d k (copies n k)

theorem id_location (i : Fin n) (j : Fin d) (l : Fin 4) :
    4*d*i.val+4*j.val+l.val < 4*d*n := by
  have h := Nat.mul_le_mul_left (4*d) i.isLt
  have h' := Nat.mul_le_mul_left 4 j.isLt
  rw [Nat.mul_succ] at h h'
  omega

end NormANN
