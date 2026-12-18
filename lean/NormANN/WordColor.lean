import NormANN.WordMark
namespace NormANN.Wide
open WordRam IntMap

def product : {n : ℕ} → (Fin n → Word w) → Word w
  | 0, _ => 1
  | n+1, f => f 0 * product (n := n) (fun i => f i.succ)

theorem product_eq {f : Fin n → Word w} {g : Fin n → ℤ}
    (he : ∀ i, f i = BitVec.ofInt w (g i)) :
    product f = BitVec.ofInt w (∏ i, g i) := by
  induction n with
  | zero => rw [product,Fintype.prod_empty]; rfl
  | succ n ih =>
    rw [product,Fin.prod_univ_succ,he,ih (g := fun i => g i.succ) (fun i => he i.succ),
      BitVec.ofInt_mul]

def color (width bw r : Word w) (u : ℕ) (a : Tuple d → ℤ) (x : Point w d)
    (ω : (config u).Seed d) (thresholds : Fin (levels d) × Fin d → Fin ((2^u)^4)) :=
  let num := fun i => scale (factor width u 32) (x i)
  let den := normal width bw r u a x
  let y := allScales width u a num den ω
  let bits := fun l i => mark width u (y l i) (word w (thresholds (l,i)).val)
  positive width (product (fun l => product (bits l)))

variable {S : Setup d} {N : John d}

theorem result_bound (hs : S.Valid N) (h : Cap w (digits d S.k)) (z : Tuple d)
    (ω : (chosen d S.k).Seed d) (i : Fin (levels d) × Fin d) :
    let u := digits d S.k
    let v := normalize S.oracle (32*u) S.B S.R z
    Mag u 31 (evaluate u S.oracle v ω i.1 i.2) := by
  let u := digits d S.k
  let v := normalize S.oracle (32*u) S.B S.R z
  let y := evaluate u S.oracle v ω i.1 i.2
  have hv := normalize_pos S.oracle (32*u) S.B hs.pos z
  have hl := ((chosen d S.k).accuracy hs.ha (choose hs.hd hs.hk).1 S.B hs.pos z).1 ω
  have ht : |(Q u:ℝ)⁻¹ * y| ≤ 2 := by
    rw [← evaluate_eq u S.oracle hv ω i,← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans hl
  have hq : 0 < Q u := by unfold Q; have := Wpos u; positivity
  rw [inv_mul_eq_div,abs_div,abs_of_pos (by positivity : 0 < (Q u:ℝ)),
    div_le_iff₀ (by positivity)] at ht
  have he : |y| ≤ 2*Q u := by exact_mod_cast ht
  have hb : Mag u 1 2 := by norm_num [Mag]; linarith [h.base]
  exact he.trans ((le_abs_self _).trans (hb.mul (Qbound h)))

theorem color_eq (hs : S.Valid N) (h : Cap w (digits d S.k)) (bw : S.B ≤ w)
    (x z : Tuple d) (ω : S.Coins) {xs : Point w d}
    (hx : ∀ i, Rep (digits d S.k) 2 (xs i) ((x-z) i)) :
    color (word w w) (word w S.B) (word w S.R) (digits d S.k) S.oracle xs ω.1 ω.2 =
      S.paint z ω x := by
  let u := digits d S.k
  let v := normalize S.oracle (32*u) S.B S.R (x-z)
  let f := fun i : Fin (levels d) × Fin d =>
    sign (Q u) (evaluate u S.oracle v ω.1 i.1 i.2) (ω.2 i)
  let denom := normal (word w w) (word w S.B) (word w S.R) u S.oracle xs
  have hd := normal_eq h hs.ha (domain_of_setup hs h (x-z) ⟨0,by unfold levels; omega⟩).hd
    hx bw (radius_bound hs.hd hs.hk) hs.pos
  have hn (i : Fin d) : Rep u 34 (scale (factor (word w w) u 32) (xs i)) (v.1 i) := by
    rw [factor_eq h (by decide),powW]
    exact (hx i).times (Mag.pow2 u 32)
  have he := all_eq (domain_of_setup hs h (x-z)) hn hd ω.1
  have hp : product (fun l => product (fun i =>
      mark (word w w) u (bits w (evaluate u S.oracle v ω.1 l) i) (word w (ω.2 (l,i)).val))) =
      BitVec.ofInt w (∏ i, f i) := by
    rw [Fintype.prod_prod_type]
    exact product_eq fun l => product_eq fun i => mark_eq h (result_bound hs h (x-z) ω.1 (l,i)) _
  have habs : |∏ i, f i| = 1 := by
    rw [Finset.abs_prod]
    apply Finset.prod_eq_one
    intro i _
    unfold f sign
    split <;> norm_num
  have hmag : Mag u 0 (∏ i, f i) := by rw [Mag,habs,pow_zero]
  rw [paint_eq hs.pos]
  unfold color
  dsimp only
  erw [he,hp]
  apply Bool.eq_iff_iff.mpr
  rw [positive_iff (by have := h.width; omega),h.signed (by decide) hmag]
  change _ ↔ decide ((∏ i, f i) = 1) = true
  rw [decide_eq_true_eq]
  rcases eq_or_eq_neg_of_abs_eq habs with e|e <;> rw [e] <;> norm_num

end NormANN.Wide
