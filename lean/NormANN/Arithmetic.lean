import NormANN.Counter
import NormANN.Shift

namespace NormANN.Asm
open WordRam

abbrev Bank := R → ℕ
def read (f : Bank) : Op → ℕ
  | .imm x => x
  | .reg r => f r

def realize (f : Bank) (m : DataMemory w) : State w :=
  ⟨fun r => word w (f r),m⟩

theorem realize_set (f : Bank) (m : DataMemory w) (r : R) (v : ℕ) :
    (realize f m).set r (word w v) = realize (update f r v) m := by
  unfold State.set realize
  congr 1; funext i
  unfold update; split <;> rfl

theorem realize_operand (f : Bank) (m : DataMemory w) (x : Op) :
    x.eval (realize f m).regs = word w (read f x) := by cases x <;> rfl

theorem realize_counters (f : Bank) (m : DataMemory w) (x y : ℕ) :
    (realize f m).counters x y = realize (update (update f 14 x) 15 y) m := by
  rw [State.counters,realize_set,realize_set]

inductive Calc where
  | add (r : R) (x y : Op)
  | mul (r : R) (x y : Op)
  | sub (r : R) (x y : Op)
  | count (shift init : ℕ)
  | divide
  | pow

namespace Calc

def block : Calc → Block
  | add r x y => .op (.add r x y)
  | mul r x y => .op (.mul r x y)
  | sub r x y => .op (.sub r x y)
  | count r a => ((Block.op (.mov 14 (.reg 14))).seq (.op (.mov 15 (.imm a)))).seq (countLoop r)
  | divide => ((Block.op (.mov 14 (.reg 14))).seq (.op (.mov 15 (.imm 0)))).seq divLoop
  | pow => (((Block.op (.sub 14 (.reg 4) (.reg 15))).seq (.op (.sub 15 (.imm 0) (.imm 1)))).seq
    (.op (.shr 15 (.reg 15) (.reg 14)))).seq (.op (.add 15 (.reg 15) (.imm 1)))

def eval (f : Bank) : Calc → Bank
  | add r x y => update f r (read f x + read f y)
  | mul r x y => update f r (read f x * read f y)
  | sub r x y => update f r (read f x - read f y)
  | count r a => update (update f 14 0) 15 (a+Nat.clog (2^r) (f 14+1))
  | divide => update (update f 14 (f 14%f 2)) 15 (0+f 14/f 2)
  | pow => update (update f 14 (f 4-f 15)) 15 (2^(f 15))

def valid (w : ℕ) (f : Bank) : Calc → Prop
  | sub _ x y => read f y < modulus w ∧ read f y ≤ read f x
  | count r _ => 0 < r ∧ r < modulus w ∧ f 14 < modulus w
  | divide => 0 < f 2 ∧ f 2 < modulus w ∧ f 14 < modulus w
  | pow => f 4 = w ∧ f 15 ≤ w
  | _ => True

def work (f : Bank) : Calc → ℕ
  | count r _ => 2+(4*Nat.clog (2^r) (f 14+1)+1)
  | divide => 2+(4*(f 14/f 2)+1)
  | pow => 4
  | _ => 1

theorem init_run (e : Env d w) (s : State w) (a : ℕ) :
    RunsBlock e ((Block.op (.mov 14 (.reg 14))).seq (.op (.mov 15 (.imm a)))) s
      ((s.set 14 (s.regs 14)).set 15 (word w a)) 2 :=
  (RunsBlock.mov _ _).seq (RunsBlock.mov _ _)

theorem pow_run (e : Env d w) (s : State w) (h : s.regs 4 = word w w)
    (hr : s.regs 15 = word w r) (hle : r ≤ w) :
    RunsBlock e pow.block s (s.counters (w-r) (2^r)) 4 := by
  have ht := (((RunsBlock.sub (e := e) (s := s) 14 (.reg 4) (.reg 15)).seq
    (RunsBlock.sub 15 (.imm 0) (.imm 1))).seq
    (RunsBlock.shr 15 (.reg 15) (.reg 14))).seq (RunsBlock.add 15 (.reg 15) (.imm 1))
  have he : s.regs 4 - s.regs 15 = word w (w-r) := by
    rw [h,hr,word_sub w r (hle.trans_lt Nat.lt_two_pow_self) hle]
  have hw := Wide.power_eq hle
  rw [Wide.power,word_sub w r (hle.trans_lt Nat.lt_two_pow_self) hle] at hw
  simp only [Operand.eval,set_reg,set_other (h := show (14:R) ≠ 15 by decide),he] at ht
  have shadow (t : State w) (v v' : Word w) : (t.set 15 v).set 15 v' = t.set 15 v' := by
    simp [State.set,update_shadow]
  rw [shadow,shadow] at ht
  unfold State.counters
  rw [← hw]
  exact ht

theorem sound (e : Env d w) (m : DataMemory w) (f : Bank) (c : Calc) (h : c.valid w f) :
    RunsBlock e c.block (realize f m) (realize (c.eval f) m) (c.work f) := by
  cases c with
  | add r x y =>
    have ht := RunsBlock.add (s := realize f m) (e := e) r x y
    rw [realize_operand,realize_operand,word_add,realize_set] at ht
    exact ht
  | mul r x y =>
    have ht := RunsBlock.mul (s := realize f m) (e := e) r x y
    rw [realize_operand,realize_operand,word_mul,realize_set] at ht
    exact ht
  | sub r x y =>
    have ht := RunsBlock.sub (s := realize f m) (e := e) r x y
    rw [realize_operand,realize_operand,word_sub _ _ h.1 h.2,realize_set] at ht
    exact ht
  | count r a =>
    have ht := count_run e (realize f m) h.1 h.2.1 (f 14) a h.2.2
    rw [realize_counters f m 0] at ht
    exact (init_run e (realize f m) a).seq ht
  | divide =>
    have ht := div_run e (realize f m) h.1 h.2.1 rfl (f 14) 0 h.2.2
    rw [realize_counters f m (f 14%f 2)] at ht
    exact (init_run e (realize f m) 0).seq ht
  | pow =>
    have ht := pow_run e (realize f m) (congrArg (word w) h.1) rfl h.2
    rw [realize_counters,show w - f 15 = f 4 - f 15 by rw [h.1]] at ht
    exact ht

end Calc
end NormANN.Asm
