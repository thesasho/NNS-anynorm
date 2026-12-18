import NormANN.Machine
namespace NormANN.Asm
open WordRam

abbrev Op := Operand 16
abbrev Inst := Instr 16
abbrev R := Reg 16

structure State (w : ℕ) where
  regs : Registers w 16
  mem : DataMemory w

def State.pc (s : State w) (i : ℕ) : Machine w := ⟨i,s.regs,s.mem⟩
def State.set (s : State w) (j : R) (v : Word w) : State w :=
  ⟨update s.regs j v,s.mem⟩
def State.write (s : State w) (a x : Word w) : State w :=
  ⟨s.regs,update s.mem a x⟩

structure Env (d w : ℕ) where
  a : Tuple d → ℤ
  ρ : RandomMemory w
  b : ℕ
  protectedWords : ℕ
  l : Limits

def Path (e : Env d w) (p : Program) (s t : Machine w) (work : ℕ) (ports : ℕ := 0) :=
  ∀ ⦃u m c⦄, Exec p e.a e.ρ e.b e.protectedWords e.l t u m c →
    ∃ m' c', Exec p e.a e.ρ e.b e.protectedWords e.l s u m' c' ∧ m' ≤ m+work ∧ c' ≤ c+ports

variable {e : Env d w} {p : Program}

theorem Path.refl (s : Machine w) : Path e p s s 0 :=
  by intro u m c h; exact ⟨_,_,h,le_rfl,le_rfl⟩

theorem Path.weaken {s t : Machine w} (h : Path e p s t n r) (le : n ≤ m) :
    Path e p s t m r := by
  intro u a b he
  obtain ⟨a',b',h',ha,hb⟩ := h he
  exact ⟨_,_,h',by omega,by omega⟩

theorem Path.trans {s t u : Machine w} (h : Path e p s t n r) (g : Path e p t u m q) :
    Path e p s u (n+m) (r+q) := by
  intro v a b he
  obtain ⟨_,_,ht,h1,h2⟩ := g he
  obtain ⟨_,_,hs,h3,h4⟩ := h ht
  exact ⟨_,_,hs,by omega,by omega⟩

theorem Path.single {s t : Machine w} {event : Option (Access w)}
    (h : tick p e.a e.ρ s = .next t event)
    (mem : Permitted e.l e.protectedWords event)
    (port : isPort p s.pc → PortOK e.b e.a s e.l.words)
    (count : (if isPort p s.pc then 1 else 0) ≤ r) : Path e p s t 1 r := by
  intro u m c he
  exact ⟨_,_,Exec.next h mem port he,le_rfl,by omega⟩

structure Block where
  len : ℕ
  emit : ℕ → List Inst
  size : ∀ i, (emit i).length = len

namespace Block

def empty : Block := ⟨0,fun _ => [],fun _ => rfl⟩
def op (f : Inst) : Block := ⟨1,fun _ => [f],fun _ => rfl⟩

def seq (a b : Block) : Block where
  len := a.len + b.len
  emit i := a.emit i ++ b.emit (i+a.len)
  size i := by simp [a.size,b.size]

def assemble (a : Block) : Program :=
  ⟨(a.emit 0 ++ [Instr.halt (R := 16)]).toArray,List.range a.len⟩

def Installed (a : Block) (p : Program) (i : ℕ) :=
  (∀ j : Fin a.len, p.code[i+j.val]? = (a.emit i)[j.val]?) ∧
  ∀ j : Fin a.len, p.ports.contains (i+j.val) = true

variable {a b : Block} {i : ℕ}

theorem install (a : Block) : a.Installed a.assemble 0 := by
  constructor
  · intro j
    simp [assemble,List.getElem?_append_left (show j.val < (a.emit 0).length by rw [a.size]; exact j.isLt)]
  · intro j; simp [assemble]

theorem final (a : Block) (s : State w) (oracle : Tuple d → ℤ) (ρ : RandomMemory w) :
    tick a.assemble oracle ρ (s.pc a.len) = .halt := by
  have h : a.assemble.code[a.len]? = some .halt := by
    simp [assemble,a.size]
  have hp : isPort a.assemble a.len = false := by simp [isPort,assemble]
  unfold tick
  rw [if_neg (by simp [State.pc,hp])]
  unfold step
  simp only [State.pc,h]

theorem Installed.left (h : (a.seq b).Installed p i) : a.Installed p i := by
  constructor
  · intro j
    have hj := h.1 ⟨j.val,lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩
    simpa only [seq,List.getElem?_append_left (show j.val < (a.emit i).length by rw [a.size]; exact j.isLt)]
      using hj
  · intro j; exact h.2 ⟨j.val,lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩

theorem Installed.right (h : (a.seq b).Installed p i) : b.Installed p (i+a.len) := by
  have he (j : Fin b.len) : a.len+j.val < (a.seq b).len := Nat.add_lt_add_left j.isLt _
  constructor
  · intro j
    simpa [seq,List.getElem?_append_right (show (a.emit i).length ≤ a.len+j.val by rw [a.size]; omega),
      a.size,add_assoc] using h.1 ⟨_,he j⟩
  · intro j; simpa [add_assoc] using h.2 ⟨_,he j⟩

theorem Installed.first {f : Inst} (h : (op f).Installed p i) :
    p.code[i]? = some f ∧ p.ports.contains i = true :=
  ⟨h.1 ⟨0,Nat.zero_lt_one⟩, h.2 ⟨0,Nat.zero_lt_one⟩⟩

end Block

def RunsBlock (e : Env d w) (a : Block) (s t : State w) (work : ℕ) (ports : ℕ := 0) :=
  ∀ (p : Program) (i : ℕ), a.Installed p i → Path e p (s.pc i) (t.pc (i+a.len)) work ports

namespace RunsBlock
variable {a b : Block} {s t u : State w}

theorem empty (s : State w) : RunsBlock e .empty s s 0 := fun _ _ _ => Path.refl _

theorem weaken (h : RunsBlock e a s t n r) (le : n ≤ m) : RunsBlock e a s t m r :=
  fun p i hp => (h p i hp).weaken le

theorem seq (h : RunsBlock e a s t n r) (g : RunsBlock e b t u m q) :
    RunsBlock e (a.seq b) s u (n+m) (r+q) := by
  intro p i hp
  have ht := (h p i hp.left).trans (g p (i+a.len) hp.right)
  rw [Nat.add_assoc] at ht
  exact ht

theorem relax (h : RunsBlock e a s t n r) (le : r ≤ q) : RunsBlock e a s t n q := by
  intro p i hp u x y hu
  obtain ⟨_,_,h',ht,hc⟩ := h p i hp hu
  exact ⟨_,_,h',ht,by omega⟩

theorem finish (h : RunsBlock e a s t n r)
    (time : n+1 ≤ e.l.steps) (calls : r ≤ e.l.calls) :
    Runs a.assemble e.a e.ρ e.b e.protectedWords e.l (s.pc 0) (t.pc a.len) := by
  have hh := h a.assemble 0 a.install
  rw [zero_add] at hh
  obtain ⟨m,c,run,hm,hc⟩ := hh (Exec.halt (a.final t e.a e.ρ))
  exact ⟨m,c,run,by omega,by omega⟩

end RunsBlock
end NormANN.Asm
