import NormANN.WordTrial
namespace NormANN
open WordRam Wide IntMap
namespace Wide

def clamp (width bound x : Word w) :=
  if positive width (x-bound) then bound
  else if positive width (x+bound) then x else -bound

def project (width : Word w) (u : ℕ) (x g : SmallVec w d) :=
  fun i => clamp width (word w 32 * factor width u 15) (x i - g i)

def advance (width : Word w) (u : ℕ) (f : SmallVec w d → Word w)
    (x : SmallVec w d) (ω : (config u).Block d) :=
  (firstSome (attempt width u f x) (20*u) ω).map (project width u x)

theorem clamp_eq (h : Cap w u) {x b : ℤ} (hx : Mag u 48 x) (hb : Mag u 48 b) (hp : 0 ≤ b) :
    clamp (word w w) (BitVec.ofInt w b) (BitVec.ofInt w x) =
      BitVec.ofInt w (max (-b) (min b x)) := by
  have hw : 0 < w := by have := h.width; omega
  have a : positive (word w w) (BitVec.ofInt w x - BitVec.ofInt w b) ↔ b ≤ x := by
    rw [positive_iff hw,bits_sub,h.signed (by decide) (hx.minus hb h),sub_nonneg]
  have c : positive (word w w) (BitVec.ofInt w x + BitVec.ofInt w b) ↔ -b ≤ x := by
    rw [positive_iff hw,← BitVec.ofInt_add,h.signed (by decide) (hx.plus hb h)]
    omega
  unfold clamp
  by_cases ha : b ≤ x
  · rw [ite_eq_left (a.mpr ha),min_eq_left ha,max_eq_right (by omega)]
  rw [ite_eq_right (mt a.mp ha),min_eq_right (by omega)]
  by_cases hc : -b ≤ x
  · rw [ite_eq_left (c.mpr hc),max_eq_right hc]
  rw [ite_eq_right (mt c.mp hc),max_eq_left (by omega),BitVec.ofInt_neg]

theorem small_32 (h : Cap w u) : Mag u 2 32 := by
  unfold Mag; norm_num
  exact le_trans (by decide : (32:ℤ) ≤ 16^2) (pow_le_pow_left₀ (by norm_num) h.base _)

theorem bounds_U (h : Cap w u) : Mag u 17 (2*U u) := by
  rw [U,← mul_assoc,show (2:ℤ)*16=32 by norm_num]
  exact (small_32 h).mul (Mag.power u 15)

theorem box_U (h : Cap w u) {z : Tuple d} (hz : Box 2 (lift (U u) z)) (i : Fin d) :
    Mag u 17 (z i) := by
  have hh := hz i
  have h1 : 0 < U u := by have := Wpos u; unfold U; positivity
  simp only [lift,vec,PiLp.smul_apply,smul_eq_mul,inv_mul_eq_div,abs_div,
    abs_of_pos (by positivity : 0 < (U u:ℝ)),div_le_iff₀ (by positivity : 0 < (U u:ℝ))] at hh
  have ht : |z i| ≤ 2*U u := by exact_mod_cast hh
  exact ht.trans ((le_abs_self _).trans (bounds_U h))

theorem project_eq (h : Cap w u) {z g : Tuple d} (hz : Box 2 (lift (U u) z))
    (hg : ∀ i, Mag u 47 (g i)) : project (word w w) u (bits w z) (bits w g) =
      bits w (IntMap.update u z g) := by
  have he : word w 32 * factor (word w w) u 15 = BitVec.ofInt w (2*U u) := by
    rw [factor_eq h (by decide),U,← mul_assoc (2:ℤ),show (2:ℤ)*16=32 by norm_num,BitVec.ofInt_mul]
    rfl
  have hp : 0 ≤ 2*U u := by have := Wpos u; unfold U; positivity
  funext i
  simp only [project,bits,IntMap.update,he,bits_sub,neg_mul]
  exact clamp_eq h (((box_U h hz i).incBy (by decide)).minus (hg i) h)
    ((bounds_U h).incBy (by decide)) hp

end Wide
namespace Domain
variable {N : John d} {a : Tuple d → ℤ} {v : Tuple d × ℤ}
    {x : Point w d} {den : Digits w} (h : Domain w u l N a v)
include h

theorem advance_eq (hx : ∀ i, Rep u 34 (x i) (v.1 i)) (hd : Rep u 40 den v.2)
    {z : Tuple d} (hz : Box 2 (lift (U u) z)) (ω : (config u).Block d) :
    advance (word w w) u (objective (word w w) u l a x den) (bits w z) ω =
      (IntMap.step u (cost u l a v) z ω).map (bits w) := by
  erw [advance,IntMap.step,first_map (h.attempt_eq hx hd hz)]
  cases he : firstSome (tryStep u (cost u l a v) z) (20*u) ω with
  | none => rfl
  | some g =>
    simp only [Option.map_some,Option.some.injEq]
    apply project_eq h.cap hz
    obtain ⟨j,hj⟩ := firstSome_witness _ _ _ _ he
    unfold tryStep at hj
    dsimp only at hj
    split at hj
    · cases hj
      obtain ⟨hc,he⟩ := h.stencil hz (ω j)
      intro i
      exact (h.cost_bound (he i).1).minus (h.cost_bound hc) h.cap
    · contradiction

end Domain
end NormANN
