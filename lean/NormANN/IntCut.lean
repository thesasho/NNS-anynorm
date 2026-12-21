import NormANN.IntSolve
namespace NormANN.IntMap

def evaluate (u : ℕ) (a : Tuple d → ℤ) (v : Tuple d × ℤ) (ω : (config u).Seed d) :
    Fin (levels d) → Tuple d :=
  let s := fun i : Fin (levels d) => solve u i.val a v (ω i)
  if ∃ i, (s i).isNone then 0 else fun i => (s i).getD 0

theorem evaluate_eq (u : ℕ) (a : Tuple d → ℤ) {v : Tuple d × ℤ} (hv : 0 < v.2)
    (ω : (config u).Seed d) (i : Fin (levels d) × Fin d) :
    (config u).evaluate a (rationalVec v) ω i =
      ((Q u:ℝ)⁻¹ * evaluate u a v ω i.1 i.2) := by
  have he (l : Fin (levels d)) :
      (config u).component a (rationalVec v) l (ω l) =
        (solve u l.val a v (ω l)).map (lift (Q u)) := solve_eq u l.val a hv _
  have ha : (config u).abort a (rationalVec v) ω ↔
      ∃ l : Fin (levels d), (solve u l.val a v (ω l)).isNone := by
    simp only [Config.abort,he,Option.map_eq_none_iff,Option.isNone_iff_eq_none]
  unfold Config.evaluate evaluate
  dsimp only
  by_cases h : (config u).abort a (rationalVec v) ω
  · rw [ite_eq_left h,ite_eq_left (ha.mp h)]; simp
  · rw [ite_eq_right h,ite_eq_right (mt ha.mpr h)]
    simp only [pack,PiLp.toLp_apply,he]
    cases solve u i.1.val a v (ω i.1) <;> simp [lift,vec]

def rank (q : ℤ) (m : ℕ) (x : ℤ) : ℕ :=
  (((m:ℤ)*(x*|x| + 8*q^2) + 8*q^2) / (16*q^2)).toNat

theorem rank_eq {q : ℤ} (hq : 0 < q) (m : ℕ) (x : ℤ) :
    Cut.rank m ((q:ℝ)⁻¹*x) = rank q m x := by
  have h : (0:ℝ) < q := by exact_mod_cast hq
  unfold Cut.rank rank Cut.ψ
  rw [← Int.floor_toNat,← floor_div _ (show 0 < 16*q^2 by positivity)]
  congr 2
  push_cast
  rw [abs_mul,abs_of_pos (inv_pos.mpr h)]
  field_simp
  ring

def sign (q : ℤ) (x : ℤ) (r : Fin m) : ℤ :=
  if r.val < rank q m x then -1 else 1

def paint (S : Setup d) (z : Tuple d) (ω : S.Coins) (x : Tuple d) : Bool :=
  let u := digits d S.k
  let v := normalize S.oracle (32*u) S.B (radius d S.k) (x-z)
  let y := evaluate u S.oracle v ω.1
  decide ((∏ i : Fin (levels d) × Fin d, sign (Q u) (y i.1 i.2) (ω.2 i)) = 1)

theorem normalize_pos (a : Tuple d → ℤ) (b B : ℕ) (hr : 0 < R) (z : Tuple d) :
    0 < (normalize a b B R z).2 := by
  unfold normalize
  exact lt_max_of_lt_left (by positivity)

theorem paint_eq {S : Setup d} (hr : 0 < S.R) (z : Tuple d) (ω : S.Coins) (x : Tuple d) :
    S.paint z ω x = paint S z ω x := by
  let u := digits d S.k
  let v := normalize S.oracle (32*u) S.B (radius d S.k) (x-z)
  let y := evaluate u S.oracle v ω.1
  have hv : 0 < v.2 := normalize_pos S.oracle _ _ hr _
  have hq : 0 < Q u := by unfold Q W; positivity
  have he : Cut.bit (bins d S.k) (S.map (x-z) ω.1) ω.2 =
      ((∏ i : Fin (levels d) × Fin d, sign (Q u) (y i.1 i.2) (ω.2 i) : ℤ):ℝ) := by
    rw [Int.cast_prod]
    apply Finset.prod_congr rfl
    intro i _
    have hh : S.map (x-z) ω.1 i = (Q u:ℝ)⁻¹*y i.1 i.2 := evaluate_eq u S.oracle hv ω.1 i
    simp only [Cut.sign,Cut.mark,hh,rank_eq hq,sign]
    split <;> simp
  unfold Setup.paint
  rw [he]
  apply decide_eq_decide.mpr
  exact_mod_cast Iff.rfl

def within (S : Setup d) (c : ℕ) (x z : Tuple d) : Bool :=
  let b := 32*digits d S.k
  decide (distanceNum S.oracle b S.B (radius d S.k) (x-z) ≤
    (c:ℤ)*radius d S.k*(2^b*2^S.B))

theorem within_eq (S : Setup d) (c : ℕ) (x z : Tuple d) :
    within S c x z ↔ S.dist x z ≤ c*(S.R:ℝ) := by
  unfold within Setup.dist estimate
  dsimp only
  rw [decide_eq_true_eq,div_le_iff₀ (by positivity)]
  norm_cast

end NormANN.IntMap
