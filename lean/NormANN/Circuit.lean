import NormANN.While
import NormANN.WordColor
namespace NormANN.Asm
open WordRam

/-- Scratch lifetimes are nested. Larger slot numbers are available to callees. -/
structure Keep (m t : Store w) (k : ℕ) : Prop where
  loc : ∀ i : Slot, i.val < k → t.loc i = m.loc i
  data : t.data = m.data

namespace Keep
variable {m t u : Store w}

theorem refl (m : Store w) (k : ℕ) : Keep m m k := ⟨fun _ _ => rfl,rfl⟩

theorem trans (a : Keep m t k) (b : Keep t u n) (hn : k ≤ n) : Keep m u k :=
  ⟨fun i hi => (b.loc i (by omega)).trans (a.loc i hi),b.data.trans a.data⟩

theorem mono (h : Keep m t k) (hn : n ≤ k) : Keep m t n :=
  ⟨fun i hi => h.loc i (by omega),h.data⟩

theorem set (m : Store w) (i : Slot) (x : Word w) (h : k ≤ i.val) :
    Keep m (m.set i x) k :=
  ⟨fun j hj => update_other _ _ _ _ (show j ≠ i by intro e; subst j; omega),rfl⟩

theorem save (a : Keep m t k) (i : Slot) (v : Word w) (h : k ≤ i.val) :
    Keep m (t.set i v) k := a.trans (set t i v h) le_rfl

end Keep

@[simp] theorem Store.here (m : Store w) (i : Slot) (x : Word w) :
    (m.set i x).loc i = x := update_same _ _ _
theorem Store.other (m : Store w) (i j : Slot) (x : Word w) (hne : j ≠ i) :
    (m.set i x).loc j = m.loc j := update_other _ _ _ _ hne

theorem Run.set (c : Context d w) (m : Store w) (i : Slot) (x : Exp) (v : Word w)
    (hx : x.Small) (he : x.eval m = v) :
    Run c (Asm.assign i x) m (m.set i v) 1 := he ▸ Run.assign c m i x hx

abbrev Five := Fin 5 → Exp
def read5 (x : Five) (m : Store w) : Wide.Digits w := fun i => (x i).eval m
def flag (w : ℕ) (b : Bool) : Word w := if b then 1 else 0
theorem flag_true (hw : 0 < w) (b : Bool) : flag w b ≠ 0 ↔ b = true := by
  cases b <;> simp [flag, Nat.ne_of_gt hw]

namespace Exp
variable (m : Store w)

@[simp] theorem lit_eval (n : ℕ) : (lit n).eval m = word w n := rfl
@[simp] theorem var_eval (i : Slot) : (var i).eval m = m.loc i := rfl
@[simp] theorem get_eval (x : Exp) : (get x).eval m = m.data (x.eval m).toNat := rfl
@[simp] theorem add_eval (x y : Exp) : (x+y).eval m = x.eval m + y.eval m := rfl
@[simp] theorem sub_eval (x y : Exp) : (x-y).eval m = x.eval m - y.eval m := rfl
@[simp] theorem mul_eval (x y : Exp) : (x*y).eval m = x.eval m * y.eval m := rfl
@[simp] theorem mod_eval (x y : Exp) : (x%y).eval m = unsignedMod (x.eval m) (y.eval m) := rfl
@[simp] theorem neg_eval (x : Exp) : (-x).eval m = -x.eval m := by
  change (0 : Word w) - _ = _
  simp
@[simp] theorem nat_eval (n : ℕ) : (ofNat(n):Exp).eval m = word w n := rfl

def pow (width n : Exp) := op .shr (0-1) (width-n) + 1
def factor (width u : Exp) (p : ℕ) := pow width (lit p * u)
def nonneg (width x a b : Exp) := mux .lt x (pow width (width-1)) a b
def flip (x : Exp) := inv x
def ash (width x k : Exp) := nonneg width x (op .shr x k) (flip (op .shr (flip x) k))
def carry (width x y : Exp) := ash width x (op .shr width 1) + y
def sign (width : Exp) (x : Five) (a b : Exp) : Exp :=
  let c := carry width
  nonneg width (c (c (c (c (x 0) (x 1)) (x 2)) (x 3)) (x 4)) a b

@[simp] theorem pow_eval (x y : Exp) : (pow x y).eval m = Wide.power (x.eval m) (y.eval m) := rfl
theorem factor_eval (x y : Exp) (p : ℕ) (hy : y.eval m = word w u) :
    (factor x y p).eval m = Wide.factor (x.eval m) u p := by
  rw [factor,pow_eval,mul_eval,lit_eval,hy,word_mul]; rfl

@[simp] theorem nonneg_eval (x y a b : Exp) : (nonneg x y a b).eval m =
    if Wide.positive (x.eval m) (y.eval m) then a.eval m else b.eval m := rfl
@[simp] theorem ash_eval (x y k : Exp) : (ash x y k).eval m =
    Wide.arshift (x.eval m) (y.eval m) (k.eval m) := rfl
@[simp] theorem carry_eval (x y z : Exp) : (carry x y z).eval m =
    Wide.carry (x.eval m) (y.eval m) (z.eval m) := rfl
theorem sign_eval (x : Exp) (y : Five) (a b : Exp) : (sign x y a b).eval m =
    if Wide.signTest (x.eval m) (read5 y m) then a.eval m else b.eval m := rfl

def scale (a : Exp) (x : Five) : Five := fun i => a*x i
def choose5 (width : Exp) (z a b : Five) : Five := fun i => sign width z (a i) (b i)
def abs5 (width : Exp) (x : Five) : Five := choose5 width x x (-x)

@[simp] theorem read_sub (x y : Five) : read5 (x-y) m = read5 x m - read5 y m := rfl
@[simp] theorem read_neg (x : Five) : read5 (-x) m = -read5 x m := funext fun i => neg_eval m (x i)
@[simp] theorem read_scale (a : Exp) (x : Five) :
    read5 (scale a x) m = Wide.scale (a.eval m) (read5 x m) := rfl
@[simp] theorem read_choose (x : Exp) (z a b : Five) :
    read5 (choose5 x z a b) m =
      if Wide.signTest (x.eval m) (read5 z m) then read5 a m else read5 b m := by
  funext i; rw [read5,choose5,sign_eval]; split <;> rfl

@[simp] theorem read_abs (width : Exp) (x : Five) :
    read5 (abs5 width x) m = Wide.absWord (width.eval m) (read5 x m) := by
  rw [abs5,read_choose,read_neg]; rfl

end Exp
end NormANN.Asm
