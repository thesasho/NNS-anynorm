import NormANN.Shift
import NormANN.Source.Algorithm.Wide
import RamLang.Logic.Contract

/-! Source semantics of the common carry routine, valid in either linked program. -/
namespace NormANN.Source.Carry
open RamLang WordRam
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def helper := Algorithm.wide.functions[0]'(by decide)

def fastCarry (x y width : Word w) : Word w :=
  let k := unsignedShiftRight width 1
  let bias : Word w := unsignedShiftRight (0 - 1) 1 + 1
  unsignedShiftRight (x + bias) k - unsignedShiftRight bias k + y

def source {w free : ℕ} {program : RamLang.Program} (rho : RandomMemory w) (x y width : Word w) (mem : DataMemory w) :
    Evaluation program rho free helper.body
      ([x,y,width].map some ++ List.replicate 9 none) mem
      (.returned (fastCarry x y width)) mem [] := by
  repeat' first
    | refine .sequence (.primitive (event := none) rfl) ?_
    | exact .ret rfl

theorem bias_nat (hw : 0 < w) :
    ((unsignedShiftRight (0 - 1 : Word w) 1) + 1).toNat = 2^(w-1) := by
  have hn : (1 : Word w).toNat = 1 :=
    word_toNat_of_lt (show 1 < modulus w from (show 1 ≤ w from hw).trans_lt Nat.lt_two_pow_self)
  have hm : modulus w = 2^(w-1) + 2^(w-1) := Nat.two_pow_pred_add_two_pow_pred hw |>.symm
  have hp : 0 < (2:ℕ)^(w-1) := by positivity
  rw [add_toNat,unsignedShiftRight_toNat,sub_toNat,hn,show (0:Word w).toNat = 0 by rfl,
      zero_add,Nat.mod_eq_of_lt (by omega : modulus w - 1 < modulus w),pow_one,
      Nat.mod_eq_of_lt (by omega)]
  omega

theorem biased_nat (hw : 0 < w) (x s : Word w) (hs : s.toNat = 2^(w-1)) :
    ((x+s).toNat : ℤ) = x.toInt + (s.toNat : ℤ) := by
  have hm : 2^w = 2^(w-1) + 2^(w-1) := (Nat.two_pow_pred_add_two_pow_pred hw).symm
  have hx := x.isLt
  rw [BitVec.toInt_eq_toNat_cond,BitVec.toNat_add]
  split
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

theorem fast_correct (hw : 0 < w) (x y : Word w) :
    fastCarry x y (word w w) = Wide.carry (word w w) x y := by
  let s := unsignedShiftRight (0 - 1 : Word w) 1 + 1
  let k := Wide.halfWidth (word w w)
  have hs : s.toNat = 2^(w-1) := bias_nat hw
  have hk : k.toNat = w/2 := by
    rw [show k = _ from Wide.half_width hw,
        word_toNat_of_lt ((Nat.div_le_self w 2).trans_lt Nat.lt_two_pow_self)]
  have div : (2:ℤ)^k.toNat ∣ (s.toNat : ℤ) := by
    rw [hs,hk]; push_cast
    exact pow_dvd_pow _ (by omega)
  have hd : ((unsignedShiftRight (x+s) k).toNat : ℤ) =
      (Wide.arshift (word w w) x k).toInt + ((unsignedShiftRight s k).toNat : ℤ) := by
    rw [unsignedShiftRight_toNat,unsignedShiftRight_toNat,Int.natCast_ediv,Int.natCast_ediv,
        biased_nat hw x s hs,Wide.arshift_eq hw]
    push_cast
    obtain ⟨a,ha⟩ := div
    rw [ha,Int.add_mul_ediv_left _ _ (by positivity),Int.mul_ediv_cancel_left _ (by positivity)]
  have hu (a : Word w) : BitVec.ofInt w (a.toNat : ℤ) = a := by
    rw [BitVec.ofInt_natCast,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have he := congrArg (BitVec.ofInt w) hd
  rw [hu,BitVec.ofInt_add,BitVec.ofInt_toInt,hu] at he
  exact congrArg (fun z => z + y) (BitVec.sub_eq_iff_eq_add.mpr he)

/-- The ordinary stack convention charges 66 body instructions, with
    no further live frames beyond the 14 words occupied by this helper. -/
theorem contract {program : RamLang.Program} (hw : 0 < w) (rho : RandomMemory w) (free : ℕ)
    (x y : Word w) (mem : DataMemory w) :
    Logic.Contract program rho free helper.body
      ([x,y,word w w].map some ++ List.replicate 9 none) mem
      (fun flow mem' trace =>
        flow = .returned (Wide.carry (word w w) x y) ∧ mem' = mem ∧ trace = []) 66 0 := by
  apply Logic.Contract.ofEvaluation (source (free := free) rho x y (word w w) mem)
  · exact ⟨congrArg Flow.returned (fast_correct hw x y),rfl,rfl⟩
  · exact Nat.le_refl 66
  · exact Nat.le_refl 0

end NormANN.Source.Carry
