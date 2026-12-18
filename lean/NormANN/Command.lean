import NormANN.ExprProof
import NormANN.WordDistance
namespace NormANN.Asm
open WordRam

variable {c : Context d w} {m z v : Store w} {s : State w} {a b : Block}

theorem Context.ne (c : Context d w) {i j : ℕ}
    (hi : i < c.l.words) (hj : j < c.l.words) (hne : i ≠ j) : word w i ≠ word w j := by
  intro he
  have hh := congrArg BitVec.toNat he
  rw [word_toNat_of_lt (hi.trans c.fits),word_toNat_of_lt (hj.trans c.fits)] at hh
  exact hne hh

theorem Holds.save (h : Holds c m s) (i : Slot) (x : Word w) :
    Holds c (m.set i x) (s.write (word w (c.top+i.val)) x) := by
  refine ⟨h.base,?_,?_,h.beyond⟩
  · intro j
    by_cases hj : j = i
    · subst j; simp [State.write,Store.set]
    · have he := c.ne (c.bound j).2.1 (c.bound i).2.1 (by simp [← Fin.ext_iff,hj])
      simp [State.write,Store.set,he,hj,h.locals]
  · intro j hj
    have he := c.ne (show j < c.l.words by have := c.space; omega) (c.bound i).2.1 (by omega)
    simp [State.write,Store.set,he,h.values _ hj]

theorem Holds.put (h : Holds c m s) {i : ℕ} (hi : i < c.top) (x : Word w) :
    Holds c (m.put i x) (s.write (word w i) x) := by
  have hl := c.space
  have hi' : i < c.l.words := by omega
  refine ⟨h.base,?_,?_,?_⟩
  · intro j
    have he := c.ne (c.bound j).2.1 hi' (by omega)
    simp [State.write,Store.put,he,h.locals]
  · intro j hj
    by_cases he : j = i
    · subst j; simp [State.write,Store.put]
    · have he' := c.ne (show j < c.l.words by omega) hi' he
      simp [State.write,Store.put,he',he,h.values _ hj]
  · intro j hj
    simp [Store.put,show j ≠ i by omega,h.beyond _ hj]

/-- One command has room for two expression trees and constant overhead. -/
def tickCost : ℕ := 2^32

def Exp.Small (x : Exp) := x.depth ≤ 14 ∧ x.cost ≤ 2^30
instance (x : Exp) : Decidable x.Small := by unfold Exp.Small; infer_instance

def Run (c : Context d w) (a : Block) (m z : Store w) (steps : ℕ) (calls : ℕ := 0) :=
  ∀ ⦃s : State w⦄, Holds c m s → ∃ t, RunsBlock c.toEnv a s t (steps*tickCost) calls ∧ Holds c z t

theorem Run.seq (ha : Run c a m z n r) (hb : Run c b z v k q) :
    Run c (a.seq b) m v (n+k) (r+q) := by
  intro s hs
  obtain ⟨t,ht,hz⟩ := ha hs
  obtain ⟨u,hu,hv⟩ := hb hz
  rw [add_mul]; exact ⟨_,ht.seq hu,hv⟩

theorem Run.weaken (h : Run c a m z n r) (hn : n ≤ k) : Run c a m z k r := by
  intro s hs
  obtain ⟨t,ht,hz⟩ := h hs
  exact ⟨_,ht.weaken (Nat.mul_le_mul_right _ hn),hz⟩

theorem Run.relax (h : Run c a m z n r) (hr : r ≤ q) : Run c a m z n q := by
  intro s hs
  obtain ⟨t,ht,hz⟩ := h hs
  exact ⟨_,ht.relax hr,hz⟩

theorem Run.empty (c : Context d w) (m : Store w) : Run c .empty m m 0 := by
  intro s hs; rw [zero_mul]; exact ⟨_,RunsBlock.empty _,hs⟩

def save (i : Slot) :=
  (Block.op (.add 1 (.reg 15) (.imm i.val))).seq (.op (.store (.reg 1) (.reg 0)))
def assign (i : Slot) (x : Exp) := (x.code 0).seq (save i)
def random (i : Slot) (x : Exp) :=
  ((x.code 0).seq (.op (.rload 0 (.reg 0)))).seq (save i)
def call (i : Slot) (x : Exp) := ((x.code 0).seq (.op .halt)).seq (save i)
def write (x y : Exp) :=
  ((x.code 0).seq (y.code 1)).seq (.op (.store (.reg 0) (.reg 1)))

theorem Holds.save_run (h : Holds c m s) (i : Slot) :
    ∃ t, RunsBlock c.toEnv (Asm.save i) s t 2 ∧ Holds c (m.set i (s.regs 0)) t := by
  have h1 := RunsBlock.add (s := s) (e := c.toEnv) 1 (.reg 15) (.imm i.val)
  simp only [Operand.eval,h.base,word_add] at h1
  let t := s.set 1 (word w (c.top+i.val))
  have ht : Holds c m t := h.set (by decide) _
  have he : t.regs 1 = word w (c.top+i.val) := set_reg ..
  have hx : t.regs 0 = s.regs 0 := set_other s 1 0 _ (by decide)
  have hl : (t.regs 1).toNat = c.top+i.val := by rw [he,word_toNat_of_lt (c.bound i).2.2]
  have h2 := RunsBlock.store (e := c.toEnv) (s := t) (.reg 1) (.reg 0)
    (show c.protectedWords ≤ (t.regs 1).toNat by rw [hl]; exact (c.bound i).1)
    (show (t.regs 1).toNat < c.l.words by rw [hl]; exact (c.bound i).2.1)
  simp only [Operand.eval,he,hx] at h2
  exact ⟨_,h1.seq h2,ht.save i _⟩

theorem Exp.start {x : Exp} (h : x.Small) (hm : Holds c m s) :
    ∃ t, RunsBlock c.toEnv (x.code 0) s t x.cost ∧ Holds c m t ∧ t.regs 0 = x.eval m := by
  obtain ⟨t,ht,hz,_,he⟩ := x.run 0 (by have := h.1; omega) hm
  exact ⟨_,ht,hz,he⟩

theorem Run.assign (c : Context d w) (m : Store w) (i : Slot) (x : Exp) (hx : x.Small) :
    Run c (Asm.assign i x) m (m.set i (x.eval m)) 1 := by
  intro s hs
  obtain ⟨t,ht,hz,he⟩ := Exp.start hx hs
  obtain ⟨u,hu,hv⟩ := hz.save_run i
  rw [he] at hv
  exact ⟨_,(ht.seq hu).weaken (m := 1*tickCost) (by have := hx.2; unfold tickCost; omega),hv⟩

theorem Run.write (c : Context d w) (m : Store w) (x y : Exp) (hx : x.Small) (hy : y.Small)
    {i : ℕ} (he : x.eval m = word w i) (lo : c.protectedWords ≤ i) (hi : i < c.top) :
    Run c (Asm.write x y) m (m.put i (y.eval m)) 1 := by
  intro s hs
  obtain ⟨t,ht,hz,he'⟩ := Exp.start hx hs
  obtain ⟨u,hu,hv,hg,hf⟩ := y.run 1 (by have := hy.1; omega) hz
  have ha : u.regs 0 = word w i := (hg 0 (by decide)).trans (he'.trans he)
  have hb : u.regs 1 = y.eval m := hf
  have hi' : i < c.l.words := by have := c.space; omega
  have hw : (u.regs 0).toNat = i := by rw [ha,word_toNat_of_lt (hi'.trans c.fits)]
  have hw' := RunsBlock.store (e := c.toEnv) (s := u) (.reg 0) (.reg 1)
    (show c.protectedWords ≤ (u.regs 0).toNat by rwa [hw])
    (show (u.regs 0).toNat < c.l.words by rwa [hw])
  simp only [Operand.eval,ha,hb] at hw'
  exact ⟨_,((ht.seq hu).seq hw').weaken (m := 1*tickCost) (by have := hx.2; have := hy.2; unfold tickCost; omega),
    hv.put hi _⟩


theorem Run.random (c : Context d w) (m : Store w) (j : Slot) (x : Exp) (hx : x.Small)
    (hi : (x.eval m).toNat < c.l.random) :
    Run c (Asm.random j x) m (m.set j (c.ρ (x.eval m))) 1 := by
  intro s hs
  obtain ⟨t,ht,hz,he⟩ := Exp.start hx hs
  have hr := RunsBlock.rload (e := c.toEnv) (s := t) 0 (.reg 0)
    (show (t.regs 0).toNat < c.l.random by rwa [he])
  simp only [Operand.eval,he] at hr
  obtain ⟨u,hu,hv⟩ := (hz.set (i := 0) (by decide) (c.ρ (x.eval m))).save_run j
  rw [set_reg] at hv
  exact ⟨_,((ht.seq hr).seq hu).weaken (m := 1*tickCost)
    (by have := hx.2; unfold tickCost; omega),hv⟩

theorem Run.call (c : Context d w) (m : Store w) (j : Slot) (x : Exp) (hx : x.Small)
    {i : ℕ} {args : Fin d → Word w} (addr : x.eval m = word w i)
    (he : i+d ≤ c.top) (ha : ∀ k, m.data (i+k.val) = args k)
    (ok : Wide.ValidCall c.a c.b args) :
    Run c (Asm.call j x) m (m.set j (Wide.port c.a args)) 1 1 := by
  intro s hs
  obtain ⟨t,ht,hz,haddr⟩ := Exp.start hx hs
  have hb : buffer (t.pc 0) d = fun k => (args k).toInt := by
    funext k
    simp only [buffer,State.pc,haddr,addr,word_add,hz.values _ (show i+k.val < c.top by omega),ha k]
  have htop := c.space
  have hp : PortOK c.b c.a (t.pc 0) c.l.words := by
    rw [PortOK,hb]
    refine ⟨?_,ok⟩
    simp only [State.pc,haddr,addr,word_toNat_of_lt
      (show i < modulus w by have := c.fits; omega)]
    omega
  have hr := RunsBlock.port (e := c.toEnv) (s := t) hp
  rw [hb] at hr
  obtain ⟨u,hu,hv⟩ := (hz.set (i := 0) (by decide) (Wide.port c.a args)).save_run j
  rw [set_reg] at hv
  exact ⟨_,((ht.seq hr).seq hu).weaken (m := 1*tickCost)
    (by have := hx.2; unfold tickCost; omega),hv⟩

def zeroTest : Test := ⟨.eq,.reg 0,.imm 0⟩
def branch (x : Exp) (y n : Block) := (x.code 0).seq (.cond zeroTest n y)

theorem test_eq {x : Word w} (h : s.regs 0 = x) :
    zeroTest.eval s = true ↔ x = 0 := by
  simp only [zeroTest,Test.eval,Comparison.test,Operand.eval,h,beq_iff_eq]
  rfl

theorem Run.yes {x : Exp} (hx : x.Small) (he : x.eval m ≠ 0) (h : Run c a m z n r) :
    Run c (branch x a b) m z (1+n) r := by
  intro s hs
  obtain ⟨t,ht,hz,he'⟩ := Exp.start hx hs
  obtain ⟨u,hu,hv⟩ := h hz
  have hh := ht.seq (RunsBlock.no (c := zeroTest) (y := b)
    (Bool.eq_false_iff.mpr (mt (test_eq he').mp he)) hu)
  rw [zero_add] at hh
  rw [add_mul]
  exact ⟨_,hh.weaken (by have := hx.2; unfold tickCost; omega),hv⟩

theorem Run.no {x : Exp} (hx : x.Small) (he : x.eval m = 0) (h : Run c b m z n r) :
    Run c (branch x a b) m z (1+n) r := by
  intro s hs
  obtain ⟨t,ht,hz,he'⟩ := Exp.start hx hs
  obtain ⟨u,hu,hv⟩ := h hz
  have hh := ht.seq (RunsBlock.yes (c := zeroTest) (n := a) ((test_eq he').mpr he) hu)
  rw [zero_add] at hh
  rw [add_mul]
  exact ⟨_,hh.weaken (by have := hx.2; unfold tickCost; omega),hv⟩

end NormANN.Asm
