import NormANN.Command
namespace NormANN.Asm
open WordRam

def repeatWhile (x : Exp) (b : Block) : Block where
  len := (x.code 0).len+1+b.len+1
  emit i := ((((x.code 0).seq (zeroTest.goto (i+((x.code 0).len+1+b.len+1)))).seq b).seq
      (.op (.jump i))).emit i
  size i := by rw [Block.size]; rfl

theorem while_layout (x : Exp) (b : Block) {p : Program} {i : ℕ}
    (h : (repeatWhile x b).Installed p i) :
    (x.code 0).Installed p i ∧
    (zeroTest.goto (i+(repeatWhile x b).len)).Installed p (i+(x.code 0).len) ∧
    b.Installed p (i+(x.code 0).len+1) ∧
    (Block.op (.jump i)).Installed p (i+(x.code 0).len+1+b.len) := by
  have h' : ((((x.code 0).seq (zeroTest.goto (i+(repeatWhile x b).len))).seq b).seq
      (.op (.jump i))).Installed p i := h
  have hj := h'.right
  have hb := h'.left.right
  change b.Installed p (i+((x.code 0).len+1)) at hb
  change (Block.op (.jump i)).Installed p (i+((x.code 0).len+1+b.len)) at hj
  rw [← add_assoc,← add_assoc] at hj
  rw [← add_assoc] at hb
  exact ⟨h'.left.left.left,h'.left.left.right,hb,hj⟩

namespace Run
variable {c : Context d w} {m z v : Store w} {b : Block} {x : Exp}

theorem stop (hx : x.Small) (he : x.eval m = 0) : Run c (repeatWhile x b) m m 1 := by
  intro s hs
  obtain ⟨t,ht,hz,hv⟩ := Exp.start hx hs
  refine ⟨t,?_,hz⟩
  intro p i hp
  obtain ⟨hl,hj,_⟩ := while_layout x b hp
  have hb := Path.branch (s := t) (e := c.toEnv) hj
  have he' := (test_eq hv).mpr he
  unfold Test.eval at he'
  rw [if_pos he'] at hb
  exact ((ht _ _ hl).trans hb).weaken (by have := hx.2; unfold tickCost; omega)

theorem more (hx : x.Small) (he : x.eval m ≠ 0) (h : Run c b m z n r)
    (g : Run c (repeatWhile x b) z v k q) : Run c (repeatWhile x b) m v (1+n+k) (r+q) := by
  intro s hs
  obtain ⟨t,ht,hz,hv⟩ := Exp.start hx hs
  obtain ⟨u,hu,hu'⟩ := h hz
  obtain ⟨l,hl,hl'⟩ := g hu'
  refine ⟨l,?_,hl'⟩
  intro p i hp
  obtain ⟨ha,hj,hb,hr⟩ := while_layout x b hp
  have hy := Path.branch (s := t) (e := c.toEnv) hj
  have he' := mt (test_eq hv).mp he
  unfold Test.eval at he'
  rw [if_neg he'] at hy
  have hrun := ((((ht _ _ ha).trans hy).trans (hu _ _ hb)).trans (Path.jump hr)).trans (hl _ _ hp)
  simp only [zero_add, add_zero] at hrun
  rw [add_mul,add_mul]
  exact hrun.weaken (by have := hx.2; unfold tickCost; omega)

/-- Iteration rule for counted loops with an invariant and uniform per-step
    bounds. A short loop may stop early by choosing its endpoint accordingly. -/
theorem loop (I : ℕ → Store w → Prop) (n : ℕ) (hx : x.Small) (hi : I 0 m)
    (body : ∀ j < n, ∀ s, I j s → x.eval s ≠ 0 ∧ ∃ t, Run c b s t k r ∧ I (j+1) t)
    (done : ∀ s, I n s → x.eval s = 0) :
    ∃ t, Run c (repeatWhile x b) m t (n*(1+k)+1) (n*r) ∧ I n t := by
  suffices ∀ a l, a+l=n → ∀ s, I a s →
      ∃ t, Run c (repeatWhile x b) s t (l*(1+k)+1) (l*r) ∧ I n t from this 0 n (by omega) m hi
  intro a l
  induction l generalizing a with
  | zero =>
    intro h s hs
    simp only [add_zero] at h
    subst a
    simp only [zero_mul,zero_add]
    exact ⟨s,stop hx (done s hs),hs⟩
  | succ l ih =>
    intro h s hs
    obtain ⟨he,t,ht,hz⟩ := body a (by omega) s hs
    obtain ⟨u,hu,hv⟩ := ih (a+1) (by omega) t hz
    rw [Nat.succ_mul l,Nat.succ_mul l,add_comm (l*r)]
    exact ⟨u,(more hx he ht hu).weaken (by omega),hv⟩

end Run
end NormANN.Asm
