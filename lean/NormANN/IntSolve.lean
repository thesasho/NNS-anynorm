import NormANN.IntTrial
namespace NormANN

theorem first_map {f : Ω → Option A} {g : Ω → Option B} {l : B → A}
    (h : ∀ x, f x = (g x).map l) (n : ℕ) (u : Fin n → Ω) :
    firstSome f n u = (firstSome g n u).map l := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [firstSome,firstSome,h,ih]; cases g (u 0) <;> rfl

namespace IntMap
open Descent

def update (u : ℕ) (x g : Tuple d) : Tuple d :=
  fun i => max (-2*U u) (min (2*U u) (x i - g i))

def step (u : ℕ) (f : Tuple d → ℤ) (x : Tuple d) (ω : (config u).Block d) :=
  (firstSome (tryStep u f x) (20*u) ω).map (update u x)

def run (u : ℕ) (f : Tuple d → ℤ) :
    (t : ℕ) → Tuple d → (Fin t → (config u).Block d) → Option (Tuple d)
  | 0, _, _ => some 0
  | t+1, x, ω => (step u f x (ω 0)).bind fun y =>
    (run u f t y (fun j => ω j.succ)).map (x + ·)

def solve (u l : ℕ) (a : Tuple d → ℤ) (v : Tuple d × ℤ) (ω : (config u).Tape d) :=
  run u (cost u l a v) ((2^u)^14) 0 ω

theorem update_eq (u : ℕ) (x g : Tuple d) :
    project (lift (U u) x - (config u).t • slope u g) = lift (U u) (update u x g) := by
  ext i
  have h : (0:ℝ) < U u := by unfold U W; positivity
  have he : (config u).t * ((config u).δ/16) = (U u:ℝ)⁻¹ := by
    simp only [config,U,W]
    push_cast; field_simp
  simp only [project,lift,vec,slope,update,PiLp.toLp_apply,PiLp.sub_apply,
    PiLp.smul_apply,smul_eq_mul]
  push_cast
  rw [← mul_assoc (config u).t,he,mul_max_of_nonneg _ _ (inv_nonneg.mpr h.le),
    mul_min_of_nonneg _ _ (inv_nonneg.mpr h.le),mul_sub]
  field_simp

variable {K : Vec d → ℝ} {f : Tuple d → ℤ} {u : ℕ}
theorem step_eq (hf : ∀ y, K (lift (D u) y) = ((config u).δ*(config u).h/16)*(f y:ℝ))
    (x : Tuple d) (ω : (config u).Block d) :
    (config u).next K (lift (U u) x) ω = (step u f x ω).map (lift (U u)) := by
  rw [Config.next,step,first_map (trial_eq hf x)]
  erw [show firstSome (tryStep u f x) (20*u) ω = firstSome (tryStep u f x) (config u).retries ω from rfl]
  cases firstSome (tryStep u f x) (config u).retries ω <;> simp [update_eq]

@[simp] theorem lift_zero (q : ℤ) : lift q (0 : Tuple d) = 0 := by ext; simp [lift,vec]

theorem lift_add (q : ℤ) (x y : Tuple d) : lift q (x+y) = lift q x + lift q y := by
  ext; simp [lift,vec,mul_add]

theorem run_eq (hf : ∀ y, K (lift (D u) y) = ((config u).δ*(config u).h/16)*(f y:ℝ))
    (t : ℕ) (x : Tuple d) (ω : Fin t → (config u).Block d) :
    sumRun ((config u).next K) t (lift (U u) x) ω = (run u f t x ω).map (lift (U u)) := by
  induction t generalizing x with
  | zero => simp [sumRun,run]
  | succ t ih =>
    rw [sumRun,run,step_eq hf]
    cases step u f x (ω 0) with
    | none => rfl
    | some y =>
      simp only [Option.map_some,Option.bind_some,ih]
      cases run u f t y (fun i => ω i.succ) <;> simp [lift_add]

theorem solve_eq (u l : ℕ) (a : Tuple d → ℤ) {v : Tuple d × ℤ} (hv : 0 < v.2)
    (ω : (config u).Tape d) :
    (config u).solve (GridTrial.computed a (config u).b (config u).A (config u).δ
      (config u).h (2^l) (rationalVec v)) ω = (solve u l a v ω).map (lift (Q u)) := by
  have he := run_eq (cost_eq u l a hv) (config u).T 0 ω
  rw [lift_zero] at he
  rw [Config.solve,solve,he]
  erw [show run u (cost u l a v) ((2^u)^14) 0 ω = run u (cost u l a v) (config u).T 0 ω from rfl]
  cases run u (cost u l a v) (config u).T 0 ω with
  | none => rfl
  | some x =>
    simp only [Option.map_some,lift,smul_smul,U,Q,W,config]
    push_cast
    congr 2
    field_simp

end IntMap
end NormANN
