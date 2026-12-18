import NormANN.SignedSquare
namespace NormANN.Cut
open FiniteProbability
noncomputable section

def mark (a : ℕ) (i : Fin M) : ℝ := if i.val < a then -1 else 1

theorem mark_abs (a : ℕ) (i : Fin M) : |mark a i| = 1 := by
  unfold mark; split <;> simp

theorem prob_prefix {a : ℕ} (ha : a ≤ M) :
    probability (fun i : Fin M => i.val < a) = a/(M:ℝ) := by
  unfold probability mean
  simp only [Fintype.card_fin]
  have he : probability (fun i : Fin M => i.val < a) = mean (fun i : Fin M => if i.val < a then 1 else 0) := (mean_indicator _).symm
  unfold probability mean at he
  rw [Fintype.card_fin] at he
  rw [he, Finset.sum_boole (fun i : Fin M => i.val < a)]
  have hc : (Finset.univ.filter (fun i : Fin M => i.val < a)).card = a := by
    obtain h|h := ha.eq_or_lt
    · subst a; simp
    · have e : Finset.univ.filter (fun i : Fin M => i.val < a) = Finset.Iio (⟨a,h⟩ : Fin M) := by
        ext i
        simp [Fin.lt_def]
      rw [e,Fin.card_Iio]
  rw [hc]

theorem mark_mono {a b : ℕ} (h : a ≤ b) (hb : b ≤ M) :
    probability (fun i : Fin M => mark a i ≠ mark b i) = (b:ℝ)/M - (a:ℝ)/M := by
  have eq : probability (fun i : Fin M => mark a i ≠ mark b i) +
      probability (fun i : Fin M => i.val < a) = probability (fun i : Fin M => i.val < b) := by
    unfold probability
    rw [← mean_add]
    apply mean_congr; intro i
    by_cases hi : i.val < a
    · simp [mark,hi,hi.trans_le h]
    · by_cases hj : i.val < b <;> norm_num [mark,hi,hj]
  rw [prob_prefix (h.trans hb),prob_prefix hb] at eq
  linarith

theorem mark_prob {a b : ℕ} (ha : a ≤ M) (hb : b ≤ M) :
    probability (fun i : Fin M => mark a i ≠ mark b i) = |(a:ℝ)/M - (b:ℝ)/M| := by
  rcases le_total a b with h|h
  · rw [abs_sub_comm,mark_mono h hb,abs_of_nonneg (sub_nonneg.mpr (by gcongr))]
  · rw [probability_congr (F := fun i : Fin M => mark b i ≠ mark a i) (fun _ => ne_comm),
      mark_mono h ha,abs_of_nonneg (sub_nonneg.mpr (by gcongr))]

def rank (M : ℕ) (x : ℝ) := ⌊M*((ψ x+8)/16)+1/2⌋₊

theorem rank_acc [NeZero M] {x : ℝ} (hx : |x| ≤ 2) :
    rank M x ≤ M ∧ |(rank M x:ℝ)/M - (ψ x+8)/16| ≤ 1/(2*M) := by
  have he : |ψ x| ≤ 4 := by
    rw [ψ,abs_mul,abs_abs]; nlinarith [abs_nonneg x]
  have hp : 0 < (M:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  obtain ⟨a,b⟩ := abs_le.mp he
  have h1 : 0 ≤ (M:ℝ)*((ψ x+8)/16)+1/2 := by nlinarith
  have h2 := Nat.floor_le h1
  have h3 := Nat.lt_floor_add_one ((M:ℝ)*((ψ x+8)/16)+1/2)
  unfold rank
  constructor
  · have ht : (M:ℝ)*((ψ x+8)/16)+1/2 < ((M+1:ℕ):ℝ) := by push_cast; nlinarith
    exact Nat.le_of_lt_succ ((Nat.floor_lt h1).mpr ht)
  · rw [abs_le]
    generalize ⌊(M:ℝ)*((ψ x+8)/16)+1/2⌋₊ = z at h2 h3 ⊢
    constructor <;> field_simp <;> linarith

theorem coord [NeZero M] {x y : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) :
    |probability (fun i : Fin M => mark (rank M x) i ≠ mark (rank M y) i) -
      |ψ x - ψ y|/16| ≤ 1/(M:ℝ) := by
  obtain ⟨ha,ha'⟩ := rank_acc (M := M) hx
  obtain ⟨hb,hb'⟩ := rank_acc (M := M) hy
  rw [mark_prob ha hb, show |ψ x - ψ y|/16 = |(ψ x+8)/16 - (ψ y+8)/16| by
    rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 16)]; ring_nf]
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [abs_le] at ha' hb' ⊢
  constructor <;> linarith [show 1/(M:ℝ) = 2*(1/(2*(M:ℝ))) by ring]

end
end NormANN.Cut
