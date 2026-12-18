import NormANN.Instruction
namespace NormANN.Asm
open WordRam

structure Test where
  cmp : Comparison
  x : Op
  y : Op

def Test.eval (c : Test) (s : State w) := c.cmp.test (c.x.eval s.regs) (c.y.eval s.regs)
def Test.goto (c : Test) (j : ℕ) := Block.op (.branch c.cmp c.x c.y j)

namespace Block
def cond (c : Test) (yes no : Block) : Block where
  len := 1+no.len+1+yes.len
  emit i := (((c.goto (i+1+no.len+1)).seq no).seq
    (op (.jump (i+(1+no.len+1+yes.len))))).emit i ++ yes.emit (i+1+no.len+1)
  size i := by simp [seq,Test.goto,op,yes.size,no.size]; omega

def loop (exit : Test) (body : Block) : Block where
  len := 1+body.len+1
  emit i := (((exit.goto (i+(1+body.len+1))).seq body).seq (op (.jump i))).emit i
  size i := by rw [Block.size]; rfl

theorem layout_cond (c : Test) (y n : Block) {p : Program} {i : ℕ}
    (h : (cond c y n).Installed p i) :
    (c.goto (i+1+n.len+1)).Installed p i ∧ n.Installed p (i+1) ∧
    (op (.jump (i+(cond c y n).len))).Installed p (i+1+n.len) ∧
    y.Installed p (i+1+n.len+1) := by
  let a := ((c.goto (i+1+n.len+1)).seq n).seq (op (.jump (i+(cond c y n).len)))
  have h' : (a.seq y).Installed p i := by
    unfold Installed at *
    have he : (a.seq y).emit i = (cond c y n).emit i := by
      change _ ++ y.emit (i+(1+n.len+1)) = _ ++ y.emit (i+1+n.len+1)
      rw [show i+(1+n.len+1) = i+1+n.len+1 by omega]; rfl
    rw [he]; exact h
  have ha : i+a.len = i+1+n.len+1 := by change i+(1+n.len+1) = _; omega
  have hj := h'.left.right
  change (op _).Installed p (i+(1+n.len)) at hj
  rw [← Nat.add_assoc] at hj
  exact ⟨h'.left.left.left,h'.left.left.right,hj,ha ▸ h'.right⟩

theorem layout_loop (c : Test) (b : Block) {p : Program} {i : ℕ}
    (h : (loop c b).Installed p i) :
    (c.goto (i+(loop c b).len)).Installed p i ∧ b.Installed p (i+1) ∧
    (op (.jump i)).Installed p (i+1+b.len) := by
  have h' : (((c.goto (i+(loop c b).len)).seq b).seq (op (.jump i))).Installed p i := h
  have hj := h'.right
  change (op _).Installed p (i+(1+b.len)) at hj
  rw [← Nat.add_assoc] at hj
  exact ⟨h'.left.left,h'.left.right,hj⟩

end Block
namespace RunsBlock
variable {s t u : State w} {e : Env d w} {c : Test} {y n b : Block}

theorem yes (he : c.eval s = true) (h : RunsBlock e y s t k r) :
    RunsBlock e (.cond c y n) s t (k+2) r := by
  intro p i hp
  obtain ⟨hj,_,_,hy⟩ := Block.layout_cond _ _ _ hp
  have hb := Path.branch (s := s) (e := e) hj
  unfold Test.eval at he
  rw [if_pos he] at hb
  have ht := hb.trans (h _ _ hy)
  rw [show i+1+n.len+1+y.len = i+(Block.cond c y n).len by
    change _ = i+(1+n.len+1+y.len); omega] at ht
  simpa only [zero_add] using ht.weaken (show 1+k ≤ k+2 by omega)

theorem no (he : c.eval s = false) (h : RunsBlock e n s t k r) :
    RunsBlock e (.cond c y n) s t (k+2) r := by
  intro p i hp
  obtain ⟨hj,hn,ha,_⟩ := Block.layout_cond _ _ _ hp
  have hb := Path.branch (s := s) (e := e) hj
  unfold Test.eval at he
  rw [he,if_neg (by decide)] at hb
  simpa only [zero_add,add_zero] using ((hb.trans (h _ _ hn)).trans (Path.jump ha)).weaken (show 1+k+1 ≤ k+2 by omega)

theorem stop (he : c.eval s = true) : RunsBlock e (.loop c b) s s 1 := by
  intro p i hp
  have hb := Path.branch (s := s) (e := e) (Block.layout_loop _ _ hp).1
  unfold Test.eval at he
  rw [if_pos he] at hb
  exact hb

theorem more (he : c.eval s = false) (h : RunsBlock e b s t k r)
    (g : RunsBlock e (.loop c b) t u m q) : RunsBlock e (.loop c b) s u (k+2+m) (r+q) := by
  intro p i hp
  obtain ⟨hj,hn,ha⟩ := Block.layout_loop _ _ hp
  have hb := Path.branch (s := s) (e := e) hj
  unfold Test.eval at he
  rw [he,if_neg (by decide)] at hb
  simpa only [zero_add,add_zero] using (((hb.trans (h _ _ hn)).trans (Path.jump ha)).trans (g _ _ hp)).weaken (show 1+k+1+m ≤ k+2+m by omega)

end RunsBlock
end NormANN.Asm
