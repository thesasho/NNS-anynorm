import NormANN.Assembly
namespace NormANN.Asm
open WordRam

variable {e : Env d w} {p : Program} {s : State w}

theorem normal {f : Inst} (h : (Block.op f).Installed p i) (hf : f ≠ .halt) :
    isPort p i = false := by
  simp [isPort,h.first.1,hf]

namespace RunsBlock

private theorem basic {f : Inst} (hf : f ≠ .halt) {t : State w} {ev : Option (Access w)}
    (stepOK : ∀ (p : Program) (i : ℕ), p.code[i]? = some f →
      step p.code e.ρ (s.pc i) = .next (t.pc (i+1)) ev)
    (mem : Permitted e.l e.protectedWords ev) : RunsBlock e (.op f) s t 1 := by
  intro p i h
  have no := normal h hf
  refine Path.single ?_ mem (by simp [State.pc,no]) (by simp [State.pc,no])
  rw [tick,if_neg (by simp [State.pc,no])]
  exact stepOK p i h.first.1

theorem port (ok : PortOK e.b e.a (s.pc 0) e.l.words) :
    RunsBlock e (.op .halt) s (s.set 0 (BitVec.ofInt w (e.a (buffer (s.pc 0) d)))) 1 1 := by
  intro p i h
  have hp : isPort p i = true := by rw [isPort,h.first.1,h.first.2]; rfl
  refine Path.single (event := none) ?_ trivial (fun _ => ok) (by simp [State.pc,hp])
  rw [tick,if_pos (show isPort p (s.pc i).pc = true from hp)]
  rfl

theorem mov (r : R) (x : Op) :
    RunsBlock e (.op (.mov r x)) s (s.set r (x.eval s.regs)) 1 := by
  refine basic (ev := none) (by simp) ?_ trivial
  intro p i hf
  unfold step
  rw [show (s.pc i).pc = i from rfl,hf]
  rfl

theorem add (r : R) (x y : Op) :
    RunsBlock e (.op (.add r x y)) s (s.set r (x.eval s.regs + y.eval s.regs)) 1 := by
  refine basic (ev := none) (by simp) ?_ trivial
  intro p i hf
  unfold step
  rw [show (s.pc i).pc = i from rfl,hf]
  rfl

theorem sub (r : R) (x y : Op) :
    RunsBlock e (.op (.sub r x y)) s (s.set r (x.eval s.regs - y.eval s.regs)) 1 := by
  refine basic (ev := none) (by simp) ?_ trivial
  intro p i hf
  unfold step
  rw [show (s.pc i).pc = i from rfl,hf]
  rfl

theorem mul (r : R) (x y : Op) :
    RunsBlock e (.op (.mul r x y)) s (s.set r (x.eval s.regs * y.eval s.regs)) 1 := by
  refine basic (ev := none) (by simp) ?_ trivial
  intro p i hf
  unfold step
  rw [show (s.pc i).pc = i from rfl,hf]
  rfl

theorem mod (r : R) (x y : Op) :
    RunsBlock e (.op (.mod r x y)) s (s.set r (unsignedMod (x.eval s.regs) (y.eval s.regs))) 1 := by
  refine basic (ev := none) (by simp) ?_ trivial
  intro p i hf
  unfold step
  rw [show (s.pc i).pc = i from rfl,hf]
  rfl

theorem shr (r : R) (x y : Op) :
    RunsBlock e (.op (.shr r x y)) s (s.set r (unsignedShiftRight (x.eval s.regs) (y.eval s.regs))) 1 := by
  refine basic (ev := none) (by simp) ?_ trivial
  intro p i hf
  unfold step
  rw [show (s.pc i).pc = i from rfl,hf]
  rfl

theorem load (r : R) (x : Op) (hi : (x.eval s.regs).toNat < e.l.words) :
    RunsBlock e (.op (.load r x)) s (s.set r (s.mem (x.eval s.regs))) 1 := by
  refine basic (ev := some (.dataRead (x.eval s.regs) (s.mem (x.eval s.regs)))) (by simp) ?_ hi
  intro p i hf
  unfold step
  rw [show (s.pc i).pc = i from rfl,hf]
  rfl

theorem rload (r : R) (x : Op) (hi : (x.eval s.regs).toNat < e.l.random) :
    RunsBlock e (.op (.rload r x)) s (s.set r (e.ρ (x.eval s.regs))) 1 := by
  refine basic (ev := some (.randomRead (x.eval s.regs) (e.ρ (x.eval s.regs)))) (by simp) ?_ hi
  intro p i hf
  unfold step
  rw [show (s.pc i).pc = i from rfl,hf]
  rfl

theorem store (x y : Op)
    (lo : e.protectedWords ≤ (x.eval s.regs).toNat) (hi : (x.eval s.regs).toNat < e.l.words) :
    RunsBlock e (.op (.store x y)) s (s.write (x.eval s.regs) (y.eval s.regs)) 1 := by
  refine basic (ev := some (.dataWrite (x.eval s.regs) (y.eval s.regs))) (by simp) ?_ ⟨lo,hi⟩
  intro p i hf
  unfold step
  rw [show (s.pc i).pc = i from rfl,hf]
  rfl

end RunsBlock

namespace Path
theorem branch {i j : ℕ} {cmp : Comparison} {x y : Op}
    (h : (Block.op (.branch cmp x y j)).Installed p i) :
    Path e p (s.pc i) (s.pc (if cmp.test (x.eval s.regs) (y.eval s.regs) then j else i+1)) 1 := by
  have no := normal h (by simp)
  refine single (event := none) ?_ trivial (by simp [State.pc,no]) (by simp [State.pc,no])
  rw [tick,if_neg (by simp [State.pc,no])]
  unfold step
  rw [show (s.pc i).pc = i from rfl,h.first.1]
  rfl

theorem jump {i j : ℕ} (h : (Block.op (.jump j)).Installed p i) :
    Path e p (s.pc i) (s.pc j) 1 := by
  have no := normal h (by simp)
  refine single (event := none) ?_ trivial (by simp [State.pc,no]) (by simp [State.pc,no])
  rw [tick,if_neg (by simp [State.pc,no])]
  unfold step
  rw [show (s.pc i).pc = i from rfl,h.first.1]
  rfl
end Path
end NormANN.Asm
