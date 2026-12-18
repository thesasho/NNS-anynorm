import NormANN.Trial
namespace NormANN.GridTrial
open FiniteProbability
noncomputable section

variable {P d : ℕ} {J K : Vec d → ℝ} {δ H h : ℝ} {x : Vec d}

def gap (J : Vec d → ℝ) (x : Vec d) (h : ℝ) (i : Fin d) (j : Fin d → Fin P) :=
  right J (perturb x h j) h i - left J (perturb x h j) h i

theorem gap_nonneg (p : Params d P H δ h) (hx : Box 2 x) (hj : Nearby J H)
    (i : Fin d) (j : Fin d → Fin P) : 0 ≤ gap J x h i j := by
  obtain ⟨a,ha⟩ := hj _ (p.locality hx j).2.1
  obtain ⟨lo,hi⟩ := ha.slopes p.hh i
  exact sub_nonneg.mpr (lo.trans hi)

theorem endpoint_slopes (p : Params d P H δ h) (hx : Box 2 x) (hj : Nearby J H)
    (i : Fin d) (j : Fin d → Fin P) :
    -H ≤ left J (perturb x h j) h i ∧ right J (perturb x h j) h i ≤ H := by
  let z := perturb x h j
  obtain ⟨u,v⟩ := (p.locality hx j).2.2 i
  obtain ⟨a,ha⟩ := hj _ u
  obtain ⟨b,hb⟩ := hj _ v
  have up := ha.diff_le z
  have low := hb.diff_le z
  have hh : ‖dir i h‖ = h := by simp [dir,EuclideanSpace.norm_single,abs_of_pos p.hh]
  change J (z+dir i h) - J z ≤ H * ‖z-(z+dir i h)‖ at up
  change J (z-dir i h) - J z ≤ H * ‖z-(z-dir i h)‖ at low
  rw [show z-(z+dir i h) = -dir i h by abel,norm_neg,hh] at up
  rw [sub_sub_cancel,hh] at low
  rw [left,right,le_div_iff₀ p.hh,div_le_iff₀ p.hh]
  exact ⟨by change -H*h ≤ J z-J (z-dir i h); linarith,up⟩

theorem gap_fiber (p : Params d P H δ h) (hx : Box 2 x) (hj : Nearby J H)
    (i : Fin d) (others : {j : Fin d // j ≠ i} → Fin P) :
    mean (fun t : Fin P => gap J x h i
      ((Equiv.piSplitAt i (fun _ => Fin P)).symm (t,others))) ≤ 2*H/P := by
  let point (k : ℕ) : Vec d := WithLp.toLp 2 fun q =>
    x q + h * (if he : q = i then (k:ℝ) else ((others ⟨q,he⟩).val:ℝ)+1)
  let f (k : ℕ) := right J (point k) h i
  let draw (t : Fin P) := (Equiv.piSplitAt i (fun _ => Fin P)).symm (t,others)
  have pt (t : Fin P) : perturb x h (draw t) = point (t.val+1) := by
    ext q
    by_cases he : q = i
    · subst q; simp [perturb,point,draw,Equiv.piSplitAt_symm_apply]
    · simp [perturb,point,draw,Equiv.piSplitAt_symm_apply,he]
  have inc (k : ℕ) : point (k+1) = point k + dir i h := by
    ext q
    by_cases he : q = i <;> simp [point,he]; ring
  have leq (t : Fin P) : left J (perturb x h (draw t)) h i = f t.val := by
    rw [pt,inc,left,add_sub_cancel_right]; rfl
  have eq (t : Fin P) : gap J x h i (draw t) = f (t.val+1) - f t.val := by
    rw [gap,leq,pt]
  have h0 := (endpoint_slopes p hx hj i (draw ⟨0,p.positive⟩)).1
  rw [leq] at h0
  have hP := p.positive
  have h1 := (endpoint_slopes p hx hj i (draw ⟨P-1,by omega⟩)).2
  rw [pt,show (⟨P-1,by omega⟩ : Fin P).val+1 = P by simp; omega] at h1
  change f P ≤ H at h1
  change -H ≤ f 0 at h0
  change mean (fun t => gap J x h i (draw t)) ≤ _
  simp only [mean,eq,Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun t => f (t+1)-f t),Finset.sum_range_sub]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem mean_gap (p : Params d P H δ h) (hx : Box 2 x) (hj : Nearby J H)
    (i : Fin d) : mean (gap (P := P) J x h i) ≤ 2*H/P := by
  letI : NeZero P := ⟨p.positive.ne'⟩
  rw [← mean_equiv (Equiv.piSplitAt i (fun _ => Fin P)).symm, mean_prod, mean_swap]
  exact mean_le (gap_fiber p hx hj i)

theorem failure (p : Params d P H δ h) (hx : Box 2 x) (hj : Nearby J H)
    (acc : Approx J K δ h) :
    probability (fun j : Fin d → Fin P => ¬Accept K δ h (perturb x h j)) ≤ 1/4 := by
  letI : NeZero P := ⟨p.positive.ne'⟩
  let total (j : Fin d → Fin P) := ∑ i, gap J x h i j
  have he : mean total ≤ d * (2*H/P) := by
    unfold total
    rw [mean_sum]
    simpa using Finset.sum_le_card_nsmul Finset.univ
      (fun i => mean (gap (P := P) J x h i)) (2*H/P) (fun i _ => mean_gap p hx hj i)
  have hi (j : Fin d → Fin P) (hj' : ¬Accept K δ h (perturb x h j)) :
      δ/2 ≤ total j := by
    unfold Accept at hj'
    push Not at hj'
    obtain ⟨i,hi⟩ := hj'
    obtain ⟨_,hz,hn⟩ := p.locality hx j
    obtain ⟨u,v⟩ := acc.slopes p.hh hz hn i
    apply le_trans _ (Finset.single_le_sum
      (s := Finset.univ) (f := fun i => gap J x h i j)
      (fun i _ => gap_nonneg p hx hj i j) (Finset.mem_univ i))
    unfold gap
    linarith [(abs_le.mp u).2,(abs_le.mp v).1]
  refine (probability_mono hi).trans ?_
  have hδ := p.hd
  have hP := p.positive
  apply (probability_ge_le total
    (fun j => Finset.sum_nonneg fun i _ => gap_nonneg p hx hj i j) (by positivity)).trans
  rw [div_le_iff₀ (by positivity)]
  refine he.trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith [p.count]

end
end NormANN.GridTrial
