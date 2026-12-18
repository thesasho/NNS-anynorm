import NormANN.WordDistance
namespace NormANN
open WordRam IntMap Wide GridTrial

structure Domain (w u l : ℕ) (N : John d) (a : Tuple d → ℤ) (v : Tuple d × ℤ) : Prop where
  cap : Cap w u
  dim : 1 ≤ d
  size : 13*Real.sqrt d ≤ (config u).A
  hd : (d:ℤ) ≤ W u
  hs : (2:ℝ)^l ≤ 4*Real.sqrt d
  oracle : Accurate N (32*u) a
  den : 0 < v.2
  unit : N (rationalVec v) ≤ 1
  params : Params d (config u).P (8*d) (config u).δ (config u).h

theorem domain_of_setup {S : Setup d} {N : John d} (hs : S.Valid N)
    (hc : Cap w (digits d S.k)) (z : Tuple d) (i : Fin (levels d)) :
    Domain w (digits d S.k) i.val N S.oracle
      (normalize S.oracle (32*digits d S.k) S.B S.R z) := by
  have ht := (choose hs.hd hs.hk).1
  have he := grid_guarantees hs.ha hs.hd hs.pos z S.B ht.kpos ht.ksmall ht.epos ht.input ht.bits
  refine ⟨hc,hs.hd,ht.size,?_,scale_bound hs.hd i,hs.ha,normalize_pos _ _ _ hs.pos _,he.2.2.1,ht.grid⟩
  unfold IntMap.W
  exact_mod_cast (scale_base hs.hd hs.hk).dim_le

namespace Domain
variable {N : John d} {a : Tuple d → ℤ} {v : Tuple d × ℤ} (h : Domain w u l N a v)
include h

theorem scale : |(2:ℤ)^l| ≤ W u^1 := by
  rw [abs_of_pos (by positivity),pow_one]
  have ha : (2:ℝ)^l ≤ (config u).A := by linarith [h.hs,h.size,Real.sqrt_nonneg d]
  simp only [config] at ha
  unfold IntMap.W
  exact_mod_cast ha

theorem valid {y : Tuple d} (hy : Box 3 (lift (D u) y)) :
    InBox (32*u) (argument u l v y) := by
  rw [← arg_eq u l h.den]
  apply coords_valid (by simp only [config]; positivity)
  intro i
  have vn := (PiLp.norm_apply_le (rationalVec v) i).trans ((N.lower _).trans
    (mul_le_mul_of_nonneg_left h.unit (Real.sqrt_nonneg _)))
  rw [Real.norm_eq_abs] at vn
  rw [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^l)]
  linarith [h.size,h.hs,mul_le_mul_of_nonneg_left (hy i) (by positivity : (0:ℝ) ≤ 2^l)]

theorem Dbound : |D u| ≤ W u^20 := by
  have := Wpos u
  rw [D,abs_of_pos (by positivity),pow_succ' (W u) 19]
  exact mul_le_mul_of_nonneg_right h.cap.base (by positivity)

theorem box {y : Tuple d} (hy : Box 3 (lift (D u) y)) (i : Fin d) :
    |y i| ≤ W u^21 := by
  have := Wpos u
  have hm : 0 < D u := by unfold D; positivity
  have hx := hy i
  simp only [lift,vec,PiLp.smul_apply,PiLp.toLp_apply,smul_eq_mul ,inv_mul_eq_div,abs_div,
    abs_of_pos (by positivity : 0 < (D u:ℝ))] at hx
  have he : |y i| ≤ 3*D u := by
    rw [div_le_iff₀ (by positivity)] at hx
    exact_mod_cast hx
  refine he.trans ?_
  rw [pow_succ']
  exact mul_le_mul (by linarith [h.cap.base]) ((le_abs_self _).trans h.Dbound) hm.le (by positivity)

theorem sum_sq {y : Tuple d} (hy : Box 3 (lift (D u) y)) : |square y| ≤ W u^43 := by
  have ht := Finset.sum_le_card_nsmul Finset.univ (fun i => y i ^ 2) ((W u^21)^2)
    (fun i _ => by simpa using pow_le_pow_left₀ (abs_nonneg _) (h.box hy i) 2)
  rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← pow_mul] at ht
  unfold square
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine ht.trans ?_
  rw [pow_succ' (W u) 42]
  exact mul_le_mul_of_nonneg_right h.hd (pow_nonneg (Wpos u).le 42)

end Domain
end NormANN
