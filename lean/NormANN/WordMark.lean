import NormANN.WordRun
namespace NormANN.Wide
open WordRam IntMap

def absolute (width x : Word w) := if positive width x then x else -x

def mark (width : Word w) (u : ℕ) (x j : Word w) :=
  let q := word w 16 * factor width u 29
  let square := q*q
  let offset := word w 8 * square
  let lhs := factor width u 4 * (x * absolute width x + offset) + offset
  let rhs := (j+1) * (word w 16 * square)
  if positive width (lhs-rhs) then (-1 : Word w) else 1

theorem abs_eq (h : Cap w u) {x : ℤ} (hx : Mag u 31 x) :
    absolute (word w w) (BitVec.ofInt w x) = BitVec.ofInt w |x| := by
  unfold absolute
  have he : positive (word w w) (BitVec.ofInt w x) ↔ 0 ≤ x := by
    rw [positive_iff (by have := h.width; omega),h.signed (by decide) hx]
  split
  · rename_i hz; rw [abs_of_nonneg (he.mp hz)]
  · rename_i hz; rw [abs_of_neg (not_le.mp (mt he.mpr hz)),BitVec.ofInt_neg]

theorem Qbound (h : Cap w u) : Mag u 30 (Q u) :=
  Mag.mul (by simpa [Mag] using! h.base : Mag u 1 16) (Mag.power _ _)

theorem mark_eq (h : Cap w u) {x : ℤ} (hx : Mag u 31 x) (j : Fin ((2^u)^4)) :
    mark (word w w) u (BitVec.ofInt w x) (word w j.val) =
      BitVec.ofInt w (sign (Q u) x j) := by
  let q := Q u
  let M := ((2^u)^4:ℕ)
  have hq : 0 < q := by unfold q Q; have := Wpos u; positivity
  have h16 : Mag u 1 16 := by simpa [Mag] using! h.base
  have h8 : Mag u 1 8 := by norm_num [Mag]; linarith [h.base]
  have hq2 : Mag u 60 (q*q) := (Qbound h).mul (Qbound h)
  have hoff := h8.mul hq2
  have hxx := hx.mul (show Mag u 31 |x| by simpa [Mag] using! hx)
  have hsum := hxx.plus (hoff.incBy (by decide)) h
  have hm : Mag u 4 (M:ℤ) := by simp [Mag,M,W]
  have hj : Mag u 4 ((j.val:ℤ)+1) := by
    have he : (j.val:ℤ)+1 ≤ M := by exact_mod_cast j.isLt
    exact (abs_of_nonneg (by positivity : 0 ≤ (j.val:ℤ)+1)).le.trans (he.trans ((le_abs_self _).trans hm))
  have hl := (hm.mul hsum).plus (hoff.incBy (by decide)) h
  have hr := hj.mul (h16.mul hq2)
  let delta := (M:ℤ)*(x*|x|+8*(q*q))+8*(q*q) - ((j.val:ℤ)+1)*(16*(q*q))
  have hd : Mag u 69 delta := hl.minus (hr.incBy (by decide)) h
  have cond : 0 ≤ delta ↔ j.val < rank q M x := by
    rw [rank,Int.lt_toNat,Int.lt_iff_add_one_le,Int.le_ediv_iff_mul_le (by positivity),sq]
    exact sub_nonneg
  have he : positive (word w w) (BitVec.ofInt w delta) ↔ j.val < rank q M x := by
    rw [positive_iff (by have := h.width; omega),h.signed (by decide) hd,cond]
  have em : factor (word w w) u 4 = BitVec.ofInt w M := by
    rw [factor_eq h (by decide)]; simp [M,W]
  have eq : word w 16 * factor (word w w) u 29 = BitVec.ofInt w q := by
    rw [factor_eq h (by decide),show q = 16 * W u^29 by rfl,BitVec.ofInt_mul]; rfl
  unfold mark
  dsimp only
  rw [eq,em,abs_eq h hx]
  have ed : BitVec.ofInt w (M:ℤ) * (BitVec.ofInt w x * BitVec.ofInt w |x| +
      word w 8 * (BitVec.ofInt w q * BitVec.ofInt w q)) +
      word w 8 * (BitVec.ofInt w q * BitVec.ofInt w q) -
      (word w j.val + 1) * (word w 16 * (BitVec.ofInt w q * BitVec.ofInt w q)) =
        BitVec.ofInt w delta := by
    unfold delta
    rw [← bits_sub]
    simp only [BitVec.ofInt_mul,BitVec.ofInt_add,BitVec.ofInt_natCast]
    rfl
  rw [ed]
  unfold sign
  by_cases hj' : j.val < rank q M x
  · rw [ite_eq_left (he.mpr hj'),ite_eq_left hj',BitVec.ofInt_neg]; rfl
  · rw [ite_eq_right (mt he.mp hj'),ite_eq_right hj']; rfl

end NormANN.Wide
