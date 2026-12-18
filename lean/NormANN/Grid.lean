import NormANN.Machine
import NormANN.Embedding
namespace NormANN

/-- Round down on a signed grid. Error bounds are valid at both endpoints. -/
def grid (b : ℕ) (z : Tuple d) (D : ℕ) : Tuple d :=
  fun i => 2^b * z i / D

theorem grid_valid (b : ℕ) (z : Tuple d) (hD : 0 < D) (h : maxAbs z ≤ D) :
    InBox b (grid b z D) := by
  have hp : (0:ℤ) < D := by exact_mod_cast hD
  intro i
  have he : (z i).natAbs ≤ D :=
    (Finset.le_sup (f := fun j => (z j).natAbs) (Finset.mem_univ i)).trans h
  have hh : |z i| ≤ (D:ℤ) := by simpa using (Int.ofNat_le.mpr he)
  obtain ⟨lo,hi⟩ := abs_le.mp hh
  unfold grid
  apply abs_le.mpr
  constructor
  · rw [Int.le_ediv_iff_mul_le hp, neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left lo (by positivity)
  · exact Int.ediv_le_of_le_mul hp (mul_le_mul_of_nonneg_left hi (by positivity))

theorem grid_error {D : ℕ} (b : ℕ) (z : Tuple d) (hD : 0 < D) :
    ‖(D:ℝ) • vec (grid b z D) - ((2:ℝ)^b) • vec z‖ ≤ (d:ℝ)*D := by
  have hd : Real.sqrt d ≤ d := by
    by_cases h : d = 0
    · simp [h]
    have h1 : (1:ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
  refine (box_euclidean (r := D) (by positivity) ?_).trans
    (mul_le_mul_of_nonneg_right hd (by positivity))
  intro i
  have hp : (0:ℤ) < D := by exact_mod_cast hD
  have hh : |(D:ℤ) * grid b z D i - (2:ℤ)^b * z i| ≤ D := by
    rw [grid, mul_comm (D:ℤ)]
    have lo := Int.ediv_mul_le (2^b*z i) hp.ne'
    have hi := Int.lt_ediv_add_one_mul_self (2^b*z i) hp
    rw [add_mul,one_mul] at hi
    exact abs_le.mpr ⟨by omega, by omega⟩
  simp only [PiLp.sub_apply,PiLp.smul_apply,vec,PiLp.toLp_apply,smul_eq_mul]
  exact_mod_cast hh

/-- Avoid division in the certificate by retaining the units of the numerator. -/
theorem scaled_error {N : John d} {a : Tuple d → ℤ}
    (ha : Accurate N b a) (z : Tuple d) (hD : 0 < D) (h : maxAbs z ≤ D) :
    |(D:ℝ) * a (grid b z D) - 2^b * N (vec z)| ≤ (d+1:ℝ)*D := by
  have hg := ha _ (grid_valid b z hD h)
  have ht := (N.lipschitz _ _).trans ((N.upper _).trans (grid_error b z hD))
  rw [N.smul,N.smul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) D),abs_of_pos (by positivity : (0:ℝ) < 2^b)] at ht
  apply (abs_sub_le _ ((D:ℝ) * N (vec (grid b z D))) _).trans
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) D)]
  linarith [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) D)]

theorem maxAbs_le (N : John d) (z : Tuple d) : (maxAbs z : ℝ) ≤ (d:ℝ)*N (vec z) := by
  have hd : Real.sqrt d ≤ d := by
    by_cases h : d = 0
    · simp [h]
    have h1 : (1:ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
  rw [maxAbs_eq]
  exact ((cube d).upper (vec z)).trans ((N.lower _).trans
    (mul_le_mul_of_nonneg_right hd (N.nonneg _)))

def scaleNum (B R : ℕ) (z : Tuple d) := max (2^B * R) (maxAbs z)

def distanceNum (a : Tuple d → ℤ) (b B R : ℕ) (z : Tuple d) : ℤ :=
  let D := scaleNum B R z
  D * (a (grid b z D) + d + 1)

noncomputable def estimate (a : Tuple d → ℤ) (b B R : ℕ) (z : Tuple d) : ℝ :=
  (distanceNum a b B R z : ℝ) / (2^b * 2^B)

def normalize (a : Tuple d → ℤ) (b B R : ℕ) (z : Tuple d) : Tuple d × ℤ :=
  (fun i => 2^b*z i, max (2^b * 2^B * R : ℤ) (distanceNum a b B R z))

noncomputable def rationalVec (q : Tuple d × ℤ) : Vec d := (q.2 : ℝ)⁻¹ • vec q.1

theorem normalize_eq (a : Tuple d → ℤ) (b B R : ℕ) (z : Tuple d) :
    rationalVec (normalize a b B R z) =
      (max (R:ℝ) (estimate a b B R z))⁻¹ • decode B z := by
  have hm : max (R:ℝ) (estimate a b B R z) =
      max (2^b*2^B*(R:ℝ)) (distanceNum a b B R z : ℝ) / (2^b*2^B) := by
    rw [← max_div_div_right (by positivity : (0:ℝ) ≤ 2^b * 2^B), mul_comm _ (R:ℝ),
      mul_div_cancel_right₀ _ (by positivity)]
    rfl
  ext i
  simp [hm,rationalVec,normalize,decode,vec, div_eq_mul_inv]
  field_simp


theorem distance_bound {N : John d} {a : Tuple d → ℤ} (ha : Accurate N b a)
    (hd : 1 ≤ d) (hR : 0 < R) (z : Tuple d) (B : ℕ) {κ : ℝ} (_hk : 0 ≤ κ)
    (hb : 2*((d:ℝ)+1)*d ≤ κ*2^b) :
    let u := decode B z
    N u ≤ estimate a b B R z ∧ estimate a b B R z ≤ N u + κ * max (R:ℝ) (N u) := by
  let D := scaleNum B R z
  have hp : 0 < D := lt_of_lt_of_le (by positivity) (le_max_left (2^B * R) (maxAbs z))
  obtain ⟨lo,hi⟩ := abs_le.mp (scaled_error ha z hp (le_max_right _ _))
  have de : (distanceNum a b B R z : ℝ) =
      D * ((a (grid b z D) : ℝ) + d + 1) := by simp [distanceNum,D]
  have val : N (decode B z) = N (vec z) / 2^B := by
    rw [decode,N.smul,abs_of_pos (by positivity : (0:ℝ) < (2^B:ℝ)⁻¹),inv_mul_eq_div]
  let M := max (R:ℝ) (N (decode B z))
  have hM : (D:ℝ) ≤ d * (2:ℝ)^B * M := by
    simp only [D,scaleNum,Nat.cast_max,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    have h₁ : (R:ℝ) ≤ M := le_max_left _ _
    have h₂ : N (decode B z) ≤ M := le_max_right _ _
    rw [val, div_le_iff₀ (by positivity)] at h₂
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    apply max_le
    · calc
        _ ≤ 2^B*M := mul_le_mul_of_nonneg_left h₁ (by positivity)
        _ ≤ _ := by
          rw [mul_assoc]
          exact le_mul_of_one_le_left (mul_nonneg (by positivity) ((Nat.cast_nonneg R).trans h₁)) hd'
    · exact (maxAbs_le N z).trans ((mul_le_mul_of_nonneg_left h₂
        (Nat.cast_nonneg d)).trans (le_of_eq (by ring)))
  have err : 2*((d:ℝ)+1)*D ≤ κ * M * (2^b * 2^B) := by
    have hm : 0 ≤ M := (Nat.cast_nonneg R).trans (le_max_left _ _)
    calc
      _ ≤ 2*((d:ℝ)+1) * (d * (2:ℝ)^B * M) := mul_le_mul_of_nonneg_left hM (by positivity)
      _ = 2*((d:ℝ)+1)*d * (2^B * M) := by ring
      _ ≤ κ*2^b * (2^B*M) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = _ := by ring
  change N (decode B z) ≤ _ ∧ estimate a b B R z ≤ N (decode B z) + κ * M
  unfold estimate
  rw [val, de, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity), add_mul,
    show N (vec z) / 2^B * (2^b * 2^B) = 2^b * N (vec z) by field_simp]
  constructor <;> linarith

theorem normalize_correct {N : John d} {a : Tuple d → ℤ} (ha : Accurate N b a)
    (hd : 1 ≤ d) (hR : 0 < R) (z : Tuple d) (B : ℕ) {κ : ℝ} (hk : 0 ≤ κ)
    (hb : 2*((d:ℝ)+1)*d ≤ κ*2^b) :
    let v := rationalVec (normalize a b B R z)
    N v ≤ 1 ∧ N (v - N.clip R (decode B z)) ≤ κ ∧
      ‖N.F (levels d) v - N.G R (decode B z)‖^2 ≤ 2*levels d * κ := by
  let u := decode B z
  let t := max (R:ℝ) (N u)
  let s := max (R:ℝ) (estimate a b B R z)
  obtain ⟨lo,hi⟩ := distance_bound ha hd hR z B hk hb
  have ht : 0 < t := lt_of_lt_of_le (by exact_mod_cast hR) (le_max_left _ _)
  have ht' : t ≤ s := max_le_max_left _ lo
  have hs : 0 < s := ht.trans_le ht'
  have hn : N u ≤ t := le_max_right _ _
  have he : s-t ≤ κ*t := by
    apply sub_le_iff_le_add.mpr
    apply max_le
    · linarith [show (R:ℝ) ≤ t from le_max_left _ _, mul_nonneg hk ht.le]
    · change estimate a b B R z ≤ N u + κ*t at hi
      linarith
  have ne : N (s⁻¹ • u - t⁻¹ • u) ≤ κ := by
    have hinv : s⁻¹ ≤ t⁻¹ := (inv_le_inv₀ hs ht).mpr ht'
    rw [← sub_smul,N.smul,abs_of_nonpos (sub_nonpos.mpr hinv),neg_sub]
    apply (mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hinv)).trans
    rw [sub_mul,inv_mul_cancel₀ ht.ne',inv_mul_eq_div]
    suffices 1-κ ≤ t/s by linarith
    rw [le_div_iff₀ hs]
    linarith [mul_le_mul_of_nonneg_left ht' hk]
  dsimp only
  rw [normalize_eq]
  refine ⟨?_,ne,(N.F_stability _ _ _).trans (mul_le_mul_of_nonneg_left ne (by positivity))⟩
  change N (s⁻¹ • u) ≤ 1
  rw [N.smul,abs_of_pos (inv_pos.mpr hs),inv_mul_eq_div,div_le_iff₀ hs,one_mul]
  exact hn.trans ht'



theorem grid_guarantees {N : John d} {a : Tuple d → ℤ} (ha : Accurate N b a)
    (hd : 1 ≤ d) (hR : 0 < R) (z : Tuple d) (B : ℕ) {κ η : ℝ} (hk : 0 ≤ κ)
    (hκ : κ ≤ 1/4) (he : 0 ≤ η) (ht : 2*levels d * κ ≤ (η/2)^2)
    (hb : 2*((d:ℝ)+1)*d ≤ κ*2^b) :
    let u := decode B z
    let v := rationalVec (normalize a b B R z)
    N u ≤ estimate a b B R z ∧ estimate a b B R z ≤ N u + 1/4 * max (R:ℝ) (N u) ∧
      N v ≤ 1 ∧ ‖N.F (levels d) v - N.G R u‖ ≤ η/2 := by
  obtain ⟨lo,hi⟩ := distance_bound ha hd hR z B hk hb
  obtain ⟨le,_,hl⟩ := normalize_correct ha hd hR z B hk hb
  exact ⟨lo,hi.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hκ
    (le_trans (N.nonneg _) (le_max_right _ _)))),le,le_of_sq_le_sq (hl.trans ht) (by positivity)⟩


end NormANN
