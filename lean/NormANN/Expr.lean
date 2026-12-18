import NormANN.Counter
namespace NormANN.Asm
open WordRam

abbrev Slot := Fin 256
structure Context (d w : ℕ) extends Env d w where
  top : ℕ
  reserved : protectedWords ≤ top
  space : top+256 ≤ l.words
  fits : l.words < modulus w

structure Store (w : ℕ) where
  loc : Slot → Word w
  data : ℕ → Word w

def Store.set (m : Store w) (i : Slot) (v : Word w) : Store w :=
  ⟨update m.loc i v, m.data⟩
def Store.put (m : Store w) (i : ℕ) (v : Word w) : Store w :=
  ⟨m.loc, update m.data i v⟩

structure Holds (c : Context d w) (m : Store w) (s : State w) : Prop where
  base : s.regs 15 = word w c.top
  locals : ∀ i : Slot, s.mem (word w (c.top+i.val)) = m.loc i
  values : ∀ i, i < c.top → s.mem (word w i) = m.data i
  beyond : ∀ i, c.top ≤ i → m.data i = 0

variable {c : Context d w} {m : Store w} {s t u : State w}

theorem Context.bound (c : Context d w) (i : Slot) :
    c.protectedWords ≤ c.top+i.val ∧ c.top+i.val < c.l.words ∧ c.top+i.val < modulus w := by
  have := c.reserved; have := c.space; have := c.fits; omega

theorem Context.address (c : Context d w) : (word w c.top).toNat = c.top :=
  word_toNat_of_lt (by have := c.space; have := c.fits; omega)

theorem Holds.set (h : Holds c m s) {i : R} (hi : i.val < 15) (x : Word w) :
    Holds c m (s.set i x) :=
  ⟨by rw [set_other s i 15 x (by intro he; subst i; exact (by decide : ¬ (15:R).val < 15) hi),h.base], h.locals,h.values,h.beyond⟩

theorem Holds.get (h : Holds c m s) {x : Word w} (hx : x.toNat < c.top) :
    s.mem x = m.data x.toNat := by
  simpa only [show word w x.toNat = x from by simp [word]] using h.values _ hx

inductive Bin where
  | add | sub | mul | shr | mod

def Bin.eval (b : Bin) (x y : Word w) := match b with
  | add => x+y
  | sub => x-y
  | mul => x*y
  | shr => unsignedShiftRight x y
  | mod => unsignedMod x y

def Bin.code (b : Bin) (i j : R) : Inst := match b with
  | add => .add i (.reg i) (.reg j)
  | sub => .sub i (.reg i) (.reg j)
  | mul => .mul i (.reg i) (.reg j)
  | shr => .shr i (.reg i) (.reg j)
  | mod => .mod i (.reg i) (.reg j)

theorem Bin.run (b : Bin) (e : Env d w) (s : State w) (i j : R) :
    RunsBlock e (.op (b.code i j)) s (s.set i (b.eval (s.regs i) (s.regs j))) 1 := by
  cases b
  · exact RunsBlock.add i (.reg i) (.reg j)
  · exact RunsBlock.sub i (.reg i) (.reg j)
  · exact RunsBlock.mul i (.reg i) (.reg j)
  · exact RunsBlock.shr i (.reg i) (.reg j)
  · exact RunsBlock.mod i (.reg i) (.reg j)

/-- Register 15 points just past the data area. Reads outside the area
    synthesize zero, so a computed address can never expose a local. -/
inductive Exp where
  | lit (k : ℕ)
  | var (i : Slot)
  | inv (x : Exp)
  | get (x : Exp)
  | op (b : Bin) (x y : Exp)
  | mux (test : Comparison) (x y a b : Exp)

namespace Exp
instance : Add Exp := ⟨op .add⟩
instance : Sub Exp := ⟨op .sub⟩
instance : Mul Exp := ⟨op .mul⟩
instance : Neg Exp := ⟨fun x => lit 0 - x⟩
instance : Mod Exp := ⟨op .mod⟩
instance : OfNat Exp n := ⟨lit n⟩

def eval (m : Store w) : Exp → Word w
  | lit n => word w n
  | var i => m.loc i
  | inv x => 0-x.eval m-1
  | get x => m.data (x.eval m).toNat
  | op b x y => b.eval (x.eval m) (y.eval m)
  | mux cmp x y a b => if cmp.test (x.eval m) (y.eval m) then a.eval m else b.eval m

def depth : Exp → ℕ
  | lit _ | var _ => 1
  | inv x | get x => x.depth
  | op _ x y => max x.depth (y.depth+1)
  | mux _ x y a b => max (max x.depth (y.depth+1)) (max a.depth b.depth)

def cost : Exp → ℕ
  | lit _ => 1
  | var _ => 2
  | inv x => x.cost+2
  | get x => x.cost+3
  | op _ x y => x.cost + y.cost + 1
  | mux _ x y a b => x.cost+y.cost+(max a.cost b.cost+2)

def reg (n : ℕ) : R := ⟨n%16,Nat.mod_lt _ (by decide)⟩

def code (n : ℕ) : Exp → Block
  | lit k => .op (.mov (reg n) (.imm k))
  | var i => (Block.op (.add (reg n) (.reg 15) (.imm i.val))).seq
    (.op (.load (reg n) (.reg (reg n))))
  | inv x => ((x.code n).seq (.op (.sub (reg n) (.imm 0) (.reg (reg n))))).seq
    (.op (.sub (reg n) (.reg (reg n)) (.imm 1)))
  | get x => (x.code n).seq (.cond ⟨.lt,.reg (reg n),.reg 15⟩
    (.op (.load (reg n) (.reg (reg n)))) (.op (.mov (reg n) (.imm 0))))
  | op b x y => ((x.code n).seq (y.code (n+1))).seq (.op (b.code (reg n) (reg (n+1))))
  | mux cmp x y a b => ((x.code n).seq (y.code (n+1))).seq
    (.cond ⟨cmp,.reg (reg n),.reg (reg (n+1))⟩ (a.code n) (b.code n))

theorem pos (x : Exp) : 0 < x.depth := by
  induction x <;> simp only [depth] <;> omega

theorem rv {n : ℕ} (h : n < 16) : (reg n).val = n := Nat.mod_eq_of_lt h

def Same (n : ℕ) (s t : State w) := ∀ i : R, i.val < n → t.regs i = s.regs i

theorem Same.trans (a : Same n s t) (b : Same k t u) (h : n ≤ k) : Same n s u :=
  fun i hi => (b i (by omega)).trans (a i hi)

theorem sameSet (s : State w) {n : ℕ} (hn : n < 16) (x : Word w) :
    Same n s (s.set (reg n) x) :=
  fun i hi => set_other s (reg n) i x (by intro he; subst i; rw [rv hn] at hi; omega)

end Exp
end NormANN.Asm
