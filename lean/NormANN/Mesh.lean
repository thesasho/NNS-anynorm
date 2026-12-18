import NormANN.Evaluate
namespace NormANN
open GridTrial Descent
noncomputable section

def Mesh (q : ℝ) (x : Vec d) := ∀ i, ∃ z : ℤ, x i = q * z

theorem mesh_zero (q : ℝ) : Mesh q (0 : Vec d) := fun i => ⟨0, by simp⟩

theorem summed {step : Vec d → Ω → Option (Vec d)} {q : ℝ}
    (hm : ∀ x j y, Mesh q x → step x j = some y → Mesh q y)
    (n : ℕ) (x : Vec d) (hx : Mesh q x) (ω : Fin n → Ω) (u : Vec d)
    (run : sumRun step n x ω = some u) : Mesh q u := by
  induction n generalizing x u with
  | zero =>
    simp only [sumRun,Option.some.injEq] at run
    subst u
    exact mesh_zero _
  | succ n ih =>
    rw [sumRun,Option.bind_eq_some_iff] at run
    obtain ⟨y,hy,h⟩ := run
    rw [Option.map_eq_some_iff] at h
    obtain ⟨v,hv,rfl⟩ := h
    intro i
    obtain ⟨a,ha⟩ := hx i
    obtain ⟨b,hb⟩ := ih y (hm x _ y hx hy) _ v hv i
    exact ⟨a+b, by simp [ha,hb,mul_add]⟩

theorem projected {q : ℝ} {x : Vec d} (ht : ∃ n : ℤ, 2 = q*n)
    (hx : Mesh q x) : Mesh q (project x) := by
  obtain ⟨n,hn⟩ := ht
  intro i
  simp only [project,PiLp.toLp_apply]
  rcases max_choice (-2:ℝ) (min 2 (x i)) with h|h <;> rw [h]
  · exact ⟨-n, by simp [← hn]⟩
  · rcases min_choice 2 (x i) with h|h <;> rw [h]
    · exact ⟨n,hn⟩
    · exact hx i

namespace Config
variable (c : Config)

def mesh := c.t*c.δ/16

theorem next_mesh {K : Vec d → ℝ} (hk : ∀ v, ∃ n : ℤ, K v = c.δ*c.h/16*n)
    (hh : 0 < c.h) (ht : ∃ n : ℤ, 2 = c.mesh*n)
    (x : Vec d) (ω : c.Block d) (y : Vec d)
    (hx : Mesh c.mesh x) (hy : c.next K x ω = some y) : Mesh c.mesh y := by
  rw [next,Option.map_eq_some_iff] at hy
  obtain ⟨g,hg,rfl⟩ := hy
  obtain ⟨i,hi⟩ := firstSome_witness _ _ _ _ hg
  unfold attempt at hi
  dsimp only at hi
  split at hi
  · cases hi
    apply projected ht
    intro j
    let z := perturb x c.h (ω i)
    obtain ⟨n,hn⟩ := hx j
    obtain ⟨a,ha⟩ := hk (z+dir j c.h)
    obtain ⟨b,hb⟩ := hk z
    refine ⟨n-(a-b),?_⟩
    change x j - c.t*((K (z+dir j c.h) - K z)/c.h) = _
    rw [ha,hb,hn,mesh]
    push_cast
    field_simp
  · contradiction

theorem evaluate_mesh (a : Tuple d → ℤ) (hh : 0 < c.h)
    (ht : ∃ n : ℤ, 2 = c.mesh*n) (v : Vec d) (ω : c.Seed d) (i : Fin (levels d) × Fin d) :
    ∃ n : ℤ, c.evaluate a v ω i = (c.T:ℝ)⁻¹ * c.mesh * n := by
  unfold evaluate
  split
  · exact ⟨0,by simp⟩
  · rename_i h
    have he : c.component a v i.1 (ω i.1) ≠ none := fun e => h ⟨_,e⟩
    obtain ⟨u,hu⟩ := Option.ne_none_iff_exists'.mp he
    simp only [pack,PiLp.toLp_apply,hu,Option.getD_some]
    rw [component,solve,Option.map_eq_some_iff] at hu
    obtain ⟨w,hw,rfl⟩ := hu
    obtain ⟨n,hn⟩ := summed (c.next_mesh (K := computed a c.b c.A c.δ c.h (2^i.1.val) v)
      (fun _ => ⟨_,rfl⟩) hh ht) _ _ (mesh_zero _) _ _ hw i.2
    exact ⟨n,by simp [hn,mul_assoc]⟩

abbrev Slot (d : ℕ) := Fin (levels d) × Fin c.T × Fin c.retries
abbrev Stencil (d : ℕ) := Option (Fin d × Bool)
abbrev Calls (d : ℕ) := Option (c.Slot d × Stencil d)

theorem call_slots (d : ℕ) :
    Fintype.card (c.Calls d) = 1+(2*d+1)*levels d*c.T*c.retries := by
  simp [Calls,Slot,Stencil]
  ring

theorem seed_count (d : ℕ) :
    Fintype.card (c.Seed d) = c.P^(d*levels d*c.T*c.retries) := by
  simp only [Seed,Tape,Block,Draw,Fintype.card_fun,Fintype.card_fin,← pow_mul]
  congr 1
  ring

end Config
end
end NormANN
