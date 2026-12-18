import NormANN.Expr
namespace NormANN.Asm.Exp
open WordRam
variable {c : Context d w} {m : Store w} {s t : State w}

theorem run (x : Exp) (n : ℕ) (hn : n+x.depth ≤ 15) (h : Holds c m s) :
    ∃ t, RunsBlock c.toEnv (x.code n) s t x.cost ∧ Holds c m t ∧ Same n s t ∧
      t.regs (reg n) = x.eval m := by
  have hi : n < 15 := by have := x.pos; omega
  have hn' : n < 16 := by omega
  have hr : (reg n).val < 15 := by rw [rv hn']; exact hi
  induction x generalizing n s with
  | lit k =>
    exact ⟨_,RunsBlock.mov (reg n) (.imm k),h.set hr _,sameSet s hn' _,set_reg ..⟩
  | var i =>
    let t := s.set (reg n) (word w (c.top+i.val))
    have ht : RunsBlock c.toEnv (.op (.add (reg n) (.reg 15) (.imm i.val))) s t 1 := by
      have he := RunsBlock.add (s := s) (e := c.toEnv) (reg n) (.reg 15) (.imm i.val)
      simp only [Operand.eval,h.base,word_add] at he
      exact he
    have ha : t.regs (reg n) = word w (c.top+i.val) := set_reg ..
    have hb : (t.regs (reg n)).toNat < c.l.words := by
      rw [ha,word_toNat_of_lt (c.bound i).2.2]; exact (c.bound i).2.1
    refine ⟨_,ht.seq (RunsBlock.load (reg n) (.reg (reg n)) hb),
      (h.set hr _).set hr _, (sameSet s hn' _).trans (sameSet t hn' _) le_rfl,?_⟩
    rw [set_reg,Operand.eval,ha]
    exact h.locals i
  | inv x ih =>
    obtain ⟨t,ht,hm,hs,he⟩ := ih n hn h hi hn' hr
    have ha := ht.seq (RunsBlock.sub (reg n) (.imm 0) (.reg (reg n)))
    have hb := ha.seq (RunsBlock.sub (reg n) (.reg (reg n)) (.imm 1))
    refine ⟨_,hb,(hm.set hr _).set hr _,(hs.trans (sameSet t hn' _) le_rfl).trans
      (sameSet _ hn' _) le_rfl,?_⟩
    simp only [set_reg,Operand.eval,he]; rfl
  | get x ih =>
    obtain ⟨t,ht,hm,hs,he⟩ := ih n hn h hi hn' hr
    let q : Test := ⟨.lt,.reg (reg n),.reg 15⟩
    have eq : q.eval t = decide ((x.eval m).toNat < c.top) := by
      simp only [q,Test.eval,Comparison.test,Operand.eval,he,hm.base,c.address]
    by_cases hl : (x.eval m).toNat < c.top
    · have hv : (t.regs (reg n)).toNat < c.top := he.symm ▸ hl
      have hb : (t.regs (reg n)).toNat < c.l.words := by have := c.space; omega
      refine ⟨_,ht.seq (RunsBlock.yes (c := q) (by simp [eq,hl])
        (RunsBlock.load (reg n) (.reg (reg n)) hb)),hm.set hr _,
        hs.trans (sameSet t hn' _) le_rfl,?_⟩
      rw [set_reg,Operand.eval,hm.get hv,he]; rfl
    · refine ⟨_,ht.seq (RunsBlock.no (c := q) (by simp [eq,hl])
        (RunsBlock.mov (reg n) (.imm 0))),hm.set hr _,hs.trans (sameSet t hn' _) le_rfl,?_⟩
      rw [set_reg,eval,hm.beyond _ (by omega)]
      rfl
  | op b x y ix iy =>
    simp only [depth] at hn
    have hj : n+1 < 15 := by have := y.pos; omega
    obtain ⟨t,hx,ht,hs,he⟩ := ix n (by omega) h hi hn' hr
    obtain ⟨u,hy,hu,hs',he'⟩ := iy (n+1) (by omega) ht hj (by omega)
      (by rw [rv (by omega : n+1 < 16)]; exact hj)
    have hx' := hs' (reg n) (by rw [rv hn']; omega)
    refine ⟨_,(hx.seq hy).seq (b.run _ _ _ _),hu.set hr _,
      (hs.trans hs' (by omega)).trans (sameSet u hn' _) le_rfl,?_⟩
    rw [set_reg,hx',he,he']; rfl
  | mux cmp x y a b ix iy ia ib =>
    simp only [depth] at hn
    have hj : n+1 < 15 := by have := y.pos; omega
    obtain ⟨t,hx,ht,hs,he⟩ := ix n (by omega) h hi hn' hr
    obtain ⟨u,hy,hu,hs',he'⟩ := iy (n+1) (by omega) ht hj (by omega)
      (by rw [rv (by omega : n+1 < 16)]; exact hj)
    have hx' := hs' (reg n) (by rw [rv hn']; omega)
    let q : Test := ⟨cmp,.reg (reg n),.reg (reg (n+1))⟩
    have eq : q.eval u = cmp.test (x.eval m) (y.eval m) := by
      simp only [q,Test.eval,Operand.eval,hx',he,he']
    rw [eval,code,cost]
    split
    next ha =>
      obtain ⟨v,hv,hm,hs'',hz⟩ := ia n (by omega) hu hi hn' hr
      exact ⟨_,(hx.seq hy).seq (RunsBlock.yes (c := q) (eq.trans ha)
        (hv.weaken (le_max_left _ _))),hm,(hs.trans hs' (by omega)).trans hs'' le_rfl,hz⟩
    next hb =>
      obtain ⟨v,hv,hm,hs'',hz⟩ := ib n (by omega) hu hi hn' hr
      exact ⟨_,(hx.seq hy).seq (RunsBlock.no (c := q) (by simpa [eq] using hb)
        (hv.weaken (le_max_right _ _))),hm,(hs.trans hs' (by omega)).trans hs'' le_rfl,hz⟩

end NormANN.Asm.Exp
