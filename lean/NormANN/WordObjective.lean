import NormANN.Domain
namespace NormANN
open WordRam Wide IntMap

namespace Wide

def Mag (u e : ℕ) (x : ℤ) := |x| ≤ W u^e
theorem Mag.incBy {x : ℤ} (h : Mag u p x) (hp : p ≤ r) : Mag u r x :=
  h.trans (pow_le_pow_right₀ (inc u) hp)

theorem Mag.mul {x y : ℤ} (h : Mag u p x) (k : Mag u r y) : Mag u (p+r) (x*y) := by
  unfold Mag at *
  rw [abs_mul,pow_add]
  exact mul_le_mul h k (abs_nonneg _) (pow_nonneg (Wpos _).le _)

theorem Mag.plus {x y : ℤ} (h : Mag u p x) (k : Mag u p y) (hc : Cap w u) :
    Mag u (p+1) (x+y) := by
  unfold Mag at *
  refine (abs_add_le _ _).trans ?_
  rw [pow_succ']
  have hh := mul_le_mul_of_nonneg_right hc.base (pow_nonneg (Wpos u).le p)
  linarith [abs_nonneg x]

theorem Mag.minus {x y : ℤ} (h : Mag u p x) (k : Mag u p y) (hc : Cap w u) :
    Mag u (p+1) (x-y) := by
  rw [sub_eq_add_neg]; exact h.plus (by simpa [Mag] using! k) hc

theorem Mag.div {x y : ℤ} (h : Mag u p x) (hy : 0 < y) : Mag u p (x/y) := by
  have hp : 0 ≤ W u^p := pow_nonneg (Wpos _).le _
  have hd := le_mul_of_one_le_right hp (show 1 ≤ y by omega)
  obtain ⟨lo,hi⟩ := abs_le.mp h
  rw [Mag,abs_le,Int.le_ediv_iff_mul_le hy,neg_mul]
  exact ⟨by omega, Int.ediv_le_of_le_mul hy (hi.trans hd)⟩

theorem Mag.power (u p : ℕ) : Mag u p (W u^p) := le_of_eq (abs_of_nonneg (pow_nonneg (Wpos u).le _))
theorem Mag.pow2 (u p : ℕ) : Mag u p ((2:ℤ)^(p*u)) := powW u p ▸ power u p

def bits (w : ℕ) (x : Tuple d) := fun i => BitVec.ofInt w (x i)
def factor (width : Word w) (u p : ℕ) := power width (word w (p*u))

theorem factor_eq (h : Cap w u) (hp : p ≤ 256) :
    factor (word w w) u p = BitVec.ofInt w (W u^p) := by
  have := Nat.mul_le_mul_right u hp
  have := h.bits
  rw [factor,power_eq (by omega : p*u ≤ w),word,← BitVec.ofInt_natCast,powW]
  push_cast; rfl

def args (width : Word w) (u l : ℕ) (x : Point w d) (den : Digits w) (y : Fin d → Word w) :=
  let t := word w 16 * factor width u 19
  let s := power width (word w l)
  fun i => quotient width
    (scale (factor width u 31) (scale t (x i) - scale (y i*s) den))
    (scale t den) (32*u)

def sumSquares : {d : ℕ} → (Fin d → Word w) → Word w
  | 0, _ => 0
  | d+1, y => y 0*y 0 + sumSquares (d := d) (fun i => y i.succ)

def objective (width : Word w) (u l : ℕ) (a : Tuple d → ℤ) (x : Point w d)
    (den : Digits w) (y : Fin d → Word w) :=
  let b := port a (args width u l x den y)
  let r := word w 512 * factor width u 7 * b + sumSquares y + word w 16 * factor width u 12
  arshift width r (word w (12*u+5))

theorem sum_eq (w : ℕ) (y : Tuple d) : sumSquares (bits w y) = BitVec.ofInt w (square y) := by
  induction d with
  | zero => simp [sumSquares,square]
  | succ d ih =>
    unfold square
    rw [sumSquares,Fin.sum_univ_succ,BitVec.ofInt_add,sq,BitVec.ofInt_mul]
    exact congrArg (fun t => _ + t) (ih (fun i => y i.succ))

end Wide

namespace Domain
variable {N : John d} {a : Tuple d → ℤ} {v : Tuple d × ℤ}
    {x : Point w d} {den : Digits w} {y : Tuple d}
    (h : Domain w u l N a v)
include h

theorem args_eq (hx : ∀ i, Rep u 34 (x i) (v.1 i)) (hd : Rep u 40 den v.2)
    (hy : Box 3 (lift (D u) y)) (i : Fin d) :
    args (word w w) u l x den (bits w y) i = BitVec.ofInt w (argument u l v y i) := by
  have hs : l ≤ w := by
    have he := h.scale
    rw [pow_one,abs_of_pos (by positivity),W] at he
    have := h.cap.bits
    have ht := (pow_le_pow_iff_right₀ (by norm_num : (1:ℤ) < 2)).mp he
    omega
  have hs' : power (word w w) (word w l) = BitVec.ofInt w (2^l) := by
    rw [power_eq hs,word,← BitVec.ofInt_natCast]; push_cast; rfl
  have ht : word w 16 * factor (word w w) u 19 = BitVec.ofInt w (D u) := by
    rw [factor_eq h.cap (by decide),D,BitVec.ofInt_mul]; rfl
  have hz := ((hx i).times h.Dbound).grow (by decide : 20+34 ≤ 62)
  have hm : Mag u 22 (y i * 2^l) := Mag.mul (h.box hy i) h.scale
  have hb := hd.times hm
  have hw := (hz.sub hb h.cap).times (Mag.power u 31)
  have hv := hd.times h.Dbound
  have he : y i * 2^l * v.2 = v.2 * 2^l * y i := by ring
  rw [he,BitVec.ofInt_mul (y i)] at hw
  rw [mul_comm (D u) v.2] at hv
  simp only [args,ht,hs',bits,factor_eq h.cap (by decide : 31 ≤ 256)]
  exact hw.div hv h.cap (by decide) (by decide)
    (mul_pos h.den (by unfold D; have := Wpos u; positivity)) (h.valid hy i)

theorem num_bound (hy : Box 3 (lift (D u) y)) :
    Mag u 46 (512*W u^7 * a (argument u l v y) + square y + 16*W u^12) := by
  have hb : Mag u 3 512 := by
    unfold Mag
    norm_num
    exact le_trans (by decide : (512:ℤ) ≤ 16^3) (pow_le_pow_left₀ (by norm_num) h.cap.base _)
  have h16 : Mag u 1 16 := by simpa [Mag] using! h.cap.base
  have ha := (h.cap.reply h.oracle h.hd (h.valid hy)).1
  have hx := (hb.mul (Mag.power u 7)).mul (show Mag u 34 _ from ha)
  have hh := hx.plus ((show Mag u 43 _ from h.sum_sq hy).incBy (by decide)) h.cap
  exact hh.plus ((h16.mul (Mag.power u 12)).incBy (by decide)) h.cap

theorem cost_bound (hy : Box 3 (lift (D u) y)) :
    Mag u 46 (cost u l a v y) :=
  (h.num_bound hy).div (by have := Wpos u; positivity : 0 < 32*W u^12)

theorem objective_eq (hx : ∀ i, Rep u 34 (x i) (v.1 i)) (hd : Rep u 40 den v.2)
    (hy : Box 3 (lift (D u) y)) :
    ValidCall a (32*u) (args (word w w) u l x den (bits w y)) ∧
    objective (word w w) u l a x den (bits w y) = BitVec.ofInt w (cost u l a v y) := by
  obtain ⟨ok,he⟩ := h.cap.port_ok h.oracle h.hd (h.valid hy) (h.args_eq hx hd hy)
  refine ⟨ok,?_⟩
  let num := 512*W u^7 * a (argument u l v y) + square y + 16*W u^12
  have hn : word w 512 * factor (word w w) u 7 * port a (args (word w w) u l x den (bits w y))
      + sumSquares (bits w y) + word w 16 * factor (word w w) u 12 = BitVec.ofInt w num := by
    rw [he,sum_eq,factor_eq h.cap (by decide),factor_eq h.cap (by decide)]
    unfold num
    rw [BitVec.ofInt_add,BitVec.ofInt_add,BitVec.ofInt_mul,BitVec.ofInt_mul,BitVec.ofInt_mul]
    rfl
  have hs : 12*u+5 < modulus w := by
    have := h.cap.bits
    exact Nat.lt_of_le_of_lt (by omega : 12*u+5 ≤ w) Nat.lt_two_pow_self
  unfold objective
  dsimp only
  rw [hn]
  have he' : (arshift (word w w) (BitVec.ofInt w num) (word w (12*u+5))).toInt =
      cost u l a v y := by
    rw [arshift_eq (by have := h.cap.width; omega),word_toNat_of_lt hs,
      h.cap.signed (by decide) (h.num_bound hy),pow_add,← powW u 12,
      show (2:ℤ)^5=32 by norm_num,mul_comm _ 32]
    rfl
  exact (BitVec.ofInt_toInt).symm.trans (congrArg (BitVec.ofInt w) he')

end Domain
end NormANN
