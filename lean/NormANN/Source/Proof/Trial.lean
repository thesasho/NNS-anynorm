import NormANN.Source.Proof.Sample
import NormANN.Source.Proof.Numerator

namespace NormANN.Source.Objective
open WordRam RamLang Port Arithmetic Wide
open Distance (PointAt Coords Params tempLive)

set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

def live (p d i : Nat) := (i < p-2*d ∨ p ≤ i) ∧ (i < p+19 ∨ p+34 ≤ i)
def evalLive (p d i : Nat) := (i < p-d ∨ p ≤ i) ∧ (i < p+19 ∨ p+34 ≤ i)

structure Input (c : Context d w) (p x y u : Nat) (m : DataMemory w)
    (X Y : Coords d w) (a : Digits w) : Prop where
  arena : Arena c p
  cap : Cap w u
  bits : c.e.bits = 32*u
  dim : m (word w (p+1)) = word w d
  width : m (word w (p+4)) = word w w
  digits : m (word w (p+7)) = word w u
  left : PointAt p m x X
  right : PointAt p m y Y
  den : View c m (p+14) a

structure Trial (c : Context d w) (p x y u draw : Nat) (m : DataMemory w)
    (X Y : Coords d w) (a : Digits w) (v : SmallVec w d) (j : (config u).Draw d) : Prop
    extends Input c p x y u m X Y a where
  iter : VectorAt m (p-4*d) v
  seed : DrawAt p m draw u j

variable {c : Context d w} {p x y free u level draw : Nat} {m t : DataMemory w}
    {X Y : Coords d w} {a : Digits w}
variable {v : SmallVec w d} {j : (config u).Draw d} {axis : Nat} {delta : Word w}

def fixed (p d i : Nat) := (i < p-4*d ∨ p ≤ i) ∧ (i < p+19 ∨ p+34 ≤ i)

theorem Input.after (h : Input c p x y u m X Y a) (f : Keeps m t (fixed p d)) :
    Input c p x y u t X Y a := by
  have := h.arena.fit
  have sep : ∀ i, i < p-4*d → fixed p d i := by unfold fixed; omega
  exact ⟨h.arena,h.cap,h.bits,(f _ (by omega) (by unfold fixed; omega)).trans h.dim,
    (f _ (by omega) (by unfold fixed; omega)).trans h.width,
    (f _ (by omega) (by unfold fixed; omega)).trans h.digits,
    h.left.after f sep (by omega),h.right.after f sep (by omega),
    f.view h.den (by unfold fixed; omega)⟩

theorem Trial.after (h : Trial c p x y u draw m X Y a v j) (f : Keeps m t (live p d)) :
    Trial c p x y u draw t X Y a v j := by
  have := h.arena.fit
  have := h.arena.protect
  exact ⟨h.toInput.after (f.mono (by unfold fixed live; omega)),
    h.iter.after f (by unfold live; omega) (by omega),
    h.seed.after f (by unfold live; omega) (by omega)⟩

def shifted (v : SmallVec w d) (j : (config u).Draw d) (axis : Nat) (delta : Word w) :=
  sample (perturbWords (word w w) u v j) axis delta

def table (c : Context d w) (u level : Nat) (X Y : Coords d w) (a : Digits w) :=
  Wide.objective (word w w) u level c.e.oracle (normalized u X Y) a

def ok (c : Context d w) (u level : Nat) (X Y : Coords d w) (a : Digits w) (z : SmallVec w d) :=
  ValidCall c.e.oracle (32*u) (Wide.args (word w w) u level (normalized u X Y) a z)

theorem square_fold (z : SmallVec w d) (a : Word w) :
    (List.finRange d).foldl (fun s i => s+z i*z i) a = a + sumSquares z := by
  induction d generalizing a with
  | zero => simp [sumSquares]
  | succ d ih =>
    rw [List.finRange_succ,List.foldl_cons,List.foldl_map,sumSquares]
    exact (ih (fun i => z i.succ) _).trans (BitVec.add_assoc ..)

def squares (z : SmallVec w d) (n : Nat) :=
  ((List.finRange d).take n).foldl (fun s i => s+z i*z i) 0

theorem square_step (z : SmallVec w d) (i : Fin d) :
    squares z i.val + z i*z i = squares z (i.val+1) := by
  have hi : i.val < (List.finRange d).length := by simp
  conv => rhs; rw [squares,List.take_succ_eq_append_getElem hi,List.foldl_append,List.getElem_finRange]
  rfl

theorem squares_eq (z : SmallVec w d) : squares z d = sumSquares z := by
  rw [squares,List.take_of_length_le (by simp),square_fold]
  exact BitVec.zero_add _

end NormANN.Source.Objective
