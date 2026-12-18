import NormANN.Copy
import NormANN.Generator
namespace NormANN.Asm
open WordRam Exp
set_option maxRecDepth 4096

def spill : ℕ → Block
  | 0 => .op (.store (.reg 15) (.reg 0))
  | i+1 => (spill i).seq ((Block.op (.add 0 (.reg 15) (.imm (i+1)))).seq
      (.op (.store (.reg 0) (.reg (reg (i+1))))))

theorem spill_run (c : Context d w) (s : State w) (m : Store w) (h : Holds c m s)
    (n : ℕ) (hn : n < 15) :
    ∃ t l, RunsBlock c.toEnv (spill n) s t (1+n*2) ∧ Holds c l t ∧ l.data = m.data ∧
      (∀ i : R, i ≠ 0 → t.regs i = s.regs i) ∧
      ∀ i : Slot, i.val ≤ n → l.loc i = s.regs (reg i.val) := by
  induction n with
  | zero =>
    have ha : (s.regs 15).toNat = c.top := by rw [h.base,c.address]
    have hr := RunsBlock.store (e := c.toEnv) (s := s) (.reg 15) (.reg 0)
      (show c.protectedWords ≤ (s.regs 15).toNat by rw [ha]; exact c.reserved)
      (show (s.regs 15).toNat < c.l.words by rw [ha]; have := c.space; omega)
    simp only [Operand.eval,h.base] at hr
    refine ⟨_,_,hr,h.save 0 (s.regs 0),rfl,fun _ _ => rfl,?_⟩
    intro i hi; have hi' : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero hi)
    subst i; exact Store.here ..
  | succ n ih =>
    obtain ⟨t,l,ht,hl,hd,hg,he⟩ := ih (by omega)
    let j : Slot := ⟨n+1,by omega⟩
    let a := word w (c.top+j.val)
    let u := t.set 0 a
    have hu : Holds c l u := hl.set (by decide) _
    have h0 : u.regs 0 = a := set_reg ..
    have h1 := RunsBlock.add (s := t) (e := c.toEnv) 0 (.reg 15) (.imm (n+1))
    simp only [Operand.eval,hl.base,word_add] at h1
    have eq (i : R) (hi : i ≠ 0) : u.regs i = s.regs i := (set_other t 0 i a hi).trans (hg i hi)
    have hne : reg (n+1) ≠ 0 := by
      intro e; have hv := congrArg Fin.val e
      rw [rv (by omega)] at hv
      change n+1 = 0 at hv; omega
    have ha : (u.regs 0).toNat = c.top+j.val := by
      rw [h0]; exact word_toNat_of_lt (c.bound j).2.2
    have h2 := RunsBlock.store (e := c.toEnv) (s := u) (.reg 0) (.reg (reg (n+1)))
      (show c.protectedWords ≤ (u.regs 0).toNat by rw [ha]; exact (c.bound j).1)
      (show (u.regs 0).toNat < c.l.words by rw [ha]; exact (c.bound j).2.1)
    simp only [Operand.eval,h0,eq _ hne] at h2
    have run := ht.seq (h1.seq h2)
    refine ⟨_,_,run.weaken (by omega),hu.save j (s.regs (reg (n+1))),hd,eq,?_⟩
    intro i hi
    by_cases hij : i = j
    · subst i; exact Store.here ..
    · rw [Store.other _ _ _ _ hij]; exact he i (by have heq : i.val ≠ n+1 := fun e => hij (Fin.ext e); omega)

def shadow (c : Context d w) (mem : DataMemory w) : Store w :=
  ⟨fun i => mem (word w (c.top+i.val)),fun i => if i < c.top then mem (word w i) else 0⟩

theorem shadow_holds (c : Context d w) (s : State w) (h : s.regs 15 = word w c.top) :
    Holds c (shadow c s.mem) s :=
  ⟨h,fun _ => rfl,fun _ hi => (if_pos hi).symm,fun _ hi => if_neg (not_lt.mpr hi)⟩

def basePlan (build : Bool) : List Calc :=
  [if build then .mul 14 (.imm 18) (.reg 0) else .mul 14 (.imm 4) (.reg 1),
    .add 14 (.reg 5) (.reg 14), .mul 15 (.imm 3) (.reg 1), .add 14 (.reg 14) (.reg 15),
    .add 15 (.reg 14) (.reg 1)]

def boot (build : Bool) := (generate.seq (Plan.emit (basePlan build))).seq (spill 14)
def bootTime (s : Shape) := 1024*(Nat.clog 2 s.n+s.d*s.k+1)+5+(1+14*2)
def bufferBase (s : Shape) (build : Bool) := s.keep+(if build then 18*s.n else 4*s.d)
def initialBank (s : Shape) (build : Bool) :=
  update (update (params s) 14 (bufferBase s build+3*s.d)) 15 (bufferBase s build+3*s.d+s.d)

theorem base_result (s : Shape) (build : Bool) :
    Plan.result (basePlan build) (params s) = initialBank s build := by
  cases build <;> simp [basePlan,Plan.result,Calc.eval,read,update,initialBank,params,bufferBase,funext_iff]
  all_goals intro i; fin_cases i <;> rfl

end NormANN.Asm
