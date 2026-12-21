import NormANN.Source.Algorithm.Sizing
import NormANN.Source.Compiler.PortEval
import NormANN.Shift

namespace NormANN.Source.Sizing
open WordRam RamLang Port

private theorem count_step {x : ℕ} (hx : 0 < x) (hr : 0 < r) :
    Nat.clog (2^r) (x+1) = Nat.clog (2^r) (x/2^r+1)+1 := by
  have hp := one_lt_pow₀ (by decide : 1 < 2) hr.ne'
  rw [Nat.clog_of_two_le hp (by omega : 2 ≤ x+1),show x+1+2^r-1=x+2^r by omega,
    Nat.add_div_right _ (by positivity)]

def count := Algorithm.sizing.functions[2]'(by decide)
def divide := Algorithm.sizing.functions[3]'(by decide)
def power := Algorithm.sizing.functions[4]'(by decide)
def retainedSize := Algorithm.sizing.functions[5]'(by decide)

/-- The helper proofs work for both final images and any future extension. -/
structure Library (p : Port.Program) : Prop where
  id : p.id = 1
  count : p.table.functions[2]? = some Sizing.count
  divide : p.table.functions[3]? = some Sizing.divide
  power : p.table.functions[4]? = some Sizing.power
  sizing : p.table.functions[5]? = some retainedSize

private def loopOf : Stmt → Stmt
  | .seq _ (.seq loop _) => loop
  | _ => .skip

variable {p : Port.Program} {e : Port.Env d w} {free : Nat} {m : DataMemory w}

private def counters (w x r a : Nat) : Locals w := [some (word w x),some (word w r),some (word w a)]

private theorem counting (hr : 0 < r) (hr' : r < modulus w) (x a : Nat) (hx : x < modulus w) :
    Eval p e free (loopOf count.body) (counters w x r a) m
      (.next (counters w 0 r (a+Nat.clog (2^r) (x+1)))) m [] (18*Nat.clog (2^r) (x+1)+5) 0 := by
  induction x using Nat.strong_induction_on generalizing a with
  | h x ih =>
    by_cases hz : x = 0
    · subst x
      simp only [Nat.clog_one_right,Nat.mul_zero,Nat.add_zero,Nat.zero_add]
      exact .whileFalse (by change Except.ok (word w 0 != word w 0) = _; simp)
    have hlt : x/2^r < x := Nat.div_lt_self (by omega) (one_lt_pow₀ (by decide) hr.ne')
    have he : unsignedShiftRight (word w x) (word w r) = word w (x/2^r) := by
      rw [unsignedShiftRight,word_toNat_of_lt hx,word_toNat_of_lt hr',Nat.shiftRight_eq_div_pow]
    have hne := (word_eq_iff_of_lt hx (by unfold modulus; positivity : 0 < modulus w)).not.mpr hz
    rw [count_step (by omega : 0 < x) hr,
      show a+(Nat.clog (2^r) (x/2^r+1)+1)=a+1+Nat.clog (2^r) (x/2^r+1) by omega,
      show 18*(Nat.clog (2^r) (x/2^r+1)+1)+5 = 18+(18*Nat.clog (2^r) (x/2^r+1)+5) by omega]
    refine .whileContinue (xs := []) (ys := []) (i := 13) (j := 0)
      (by change Except.ok (word w x != word w 0) = _; simp [hne]) ?_ (ih _ hlt (a+1) (hlt.trans hx))
    unfold counters
    rw [← he,← word_add]
    exact .sequence (.primitive (event := none) rfl) (.primitive (event := none) rfl)

theorem count_eval (hr : 0 < r) (hr' : r < modulus w) (hx : x < modulus w) :
    Eval p e free count.body [some (word w x),some (word w r),none] m
      (.returned (word w (Nat.clog (2^r) (x+1)))) m [] (16+18*Nat.clog (2^r) (x+1)) 0 := by
  have h := counting (p := p) (e := e) (free := free) (m := m) hr hr' x 0 hx
  rw [Nat.zero_add] at h
  rw [show 16+18*Nat.clog (2^r) (x+1) = 3+(18*Nat.clog (2^r) (x+1)+5+8) by omega]
  exact .sequence (.primitive (event := none) rfl) (.sequence h (.ret rfl))

private theorem dividing (hk : 0 < k) (hk' : k < modulus w) (x a : Nat) (hx : x < modulus w) :
    Eval p e free (loopOf divide.body) (counters w x k a) m
      (.next (counters w (x%k) k (a+x/k))) m [] (19*(x/k)+6) 0 := by
  induction x using Nat.strong_induction_on generalizing a with
  | h x ih =>
    by_cases hz : x < k
    · rw [Nat.div_eq_of_lt hz,Nat.mod_eq_of_lt hz,Nat.add_zero,Nat.mul_zero,Nat.zero_add]
      exact .whileFalse (by
        change Except.ok (decide ((word w k).toNat ≤ (word w x).toNat)) = _
        simp [word_toNat_of_lt hx,word_toNat_of_lt hk',hz])
    have hlt : x-k < x := by omega
    rw [Nat.div_eq_sub_div hk (by omega : k ≤ x),Nat.mod_eq_sub_mod (by omega : k ≤ x),
      show a+((x-k)/k+1)=a+1+(x-k)/k by omega,
      show 19*((x-k)/k+1)+6 = 19+(19*((x-k)/k)+6) by omega]
    refine .whileContinue (xs := []) (ys := []) (i := 13) (j := 0) ?_ ?_ (ih _ hlt (a+1) (hlt.trans hx))
    · change Except.ok (decide ((word w k).toNat ≤ (word w x).toNat)) = _
      simp [word_toNat_of_lt hx,word_toNat_of_lt hk',Nat.le_of_not_gt hz]
    unfold counters
    rw [← word_sub x k hk' (by omega),← word_add]
    exact .sequence (.primitive (event := none) rfl) (.primitive (event := none) rfl)

theorem divide_eval (hk : 0 < k) (hk' : k < modulus w) (hx : x < modulus w) :
    Eval p e free divide.body [some (word w x),some (word w k),none] m
      (.returned (word w (x/k))) m [] (17+19*(x/k)) 0 := by
  have h := dividing (p := p) (e := e) (free := free) (m := m) hk hk' x 0 hx
  rw [Nat.zero_add] at h
  rw [show 17+19*(x/k) = 3+(19*(x/k)+6+8) by omega]
  exact .sequence (.primitive (event := none) rfl) (.sequence h (.ret rfl))

theorem power_eval (h : x ≤ w) :
    Eval p e free power.body [some (word w w),some (word w x),none,none,none,none] m
      (.returned (word w (2^x))) m [] 33 0 := by
  rw [← Wide.power_eq h]
  exact .sequence (.primitive (event := none) rfl)
    (.sequence (.primitive (event := none) rfl)
      (.sequence (.primitive (event := none) rfl)
        (.sequence (.primitive (event := none) rfl) (.ret rfl))))

end NormANN.Source.Sizing
