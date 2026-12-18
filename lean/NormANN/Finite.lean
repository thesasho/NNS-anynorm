import Probability.Finite
namespace NormANN
open FiniteProbability
noncomputable section

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

theorem probability_prod {A B : Type*} [Fintype A] [Fintype B] (E : A × B → Prop) :
    probability E = mean (fun a => probability (fun b => E (a,b))) := by
  unfold probability
  exact mean_prod _

omit [Nonempty Ω] in
theorem probability_cons (E : (Fin (n+1) → Ω) → Prop) :
    probability E = mean (fun x => probability (fun xs : Fin n → Ω => E (Fin.cons x xs))) := by
  unfold probability
  rw [← mean_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Ω)),mean_prod]
  rfl

theorem probability_all (E : Ω → Prop) (n : ℕ) :
    probability (fun xs : Fin n → Ω => ∀ i, E (xs i)) = (probability E)^n := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [probability_cons]
    calc
      _ = mean (fun x => if E x then (probability E)^n else 0) := by
        apply mean_congr; intro x
        by_cases hx : E x
        · simpa [Fin.forall_fin_succ,hx] using ih
        · simp [Fin.forall_fin_succ,hx]
      _ = _ := by rw [mean_ite E, pow_succ']; ring

theorem probability_coord {I : Type*} [Fintype I] [DecidableEq I] (i : I) (E : Ω → Prop) :
    probability (fun xs : I → Ω => E (xs i)) = probability E := by
  classical
  unfold probability
  exact mean_apply i (fun x => if E x then (1 : ℝ) else 0)

theorem tail_union {I : Type*} [Fintype I] [DecidableEq I] (E : I → Ω → Prop)
    {r : ℝ} (h : ∀ i, probability (E i) ≤ r) :
    probability (fun xs : I → Ω => ∃ i, E i (xs i)) ≤ Fintype.card I * r := by
  have a := probability_union_finset Finset.univ (fun i (xs : I → Ω) => E i (xs i))
  simp only [Finset.mem_univ,true_and,probability_coord] at a
  refine a.trans ?_
  simpa using (Finset.sum_le_card_nsmul Finset.univ (fun i => probability (E i)) r (fun i _ => h i))

end

def firstSome (f : Ω → Option α) : (n : ℕ) → (Fin n → Ω) → Option α
  | 0, _ => none
  | n+1, xs => (f (xs 0)).or (firstSome f n (fun i => xs i.succ))

@[simp] theorem firstSome_none (f : Ω → Option α) (n : ℕ) (xs : Fin n → Ω) :
    firstSome f n xs = none ↔ ∀ i, f (xs i) = none := by
  induction n with
  | zero => simp [firstSome]
  | succ n ih =>
    rw [firstSome,Fin.forall_fin_succ]
    cases e : f (xs 0) <;> simp [Option.or,ih]

theorem firstSome_witness (f : Ω → Option α) (n : ℕ) (xs : Fin n → Ω) (a : α)
    (h : firstSome f n xs = some a) : ∃ i, f (xs i) = some a := by
  induction n with
  | zero => simp [firstSome] at h
  | succ n ih =>
    rw [firstSome] at h
    cases e : f (xs 0) with
    | none =>
      rw [e] at h
      obtain ⟨i,hi⟩ := ih (fun i => xs i.succ) h
      exact ⟨i.succ,hi⟩
    | some v =>
      rw [e] at h
      exact ⟨0,e.trans h⟩

end NormANN
