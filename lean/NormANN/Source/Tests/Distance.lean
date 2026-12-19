import NormANN.Source.Proof.Distance
import NormANN.Source.Tests.Replay
import NormANN.Source.Compiler.PortLink

namespace NormANN.Source.Tests.Distance
open WordRam RamLang Source.Distance

set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

def program := Port.link Algorithm.distance "check"
def normal := Port.link Algorithm.distance "normalize"

theorem library : Library program :=
  ⟨⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem capacities : Stack.analyze program.table =
    .ok #[14,3,5,5,8,65,16,31,46,39,33,41,42,45,61,73,77,107,119,117] := by rfl

noncomputable def line : John 1 :=
  ⟨fun v => ‖v‖,fun _ => le_rfl,by simp,norm_nonneg,norm_add_le,
    fun _ _ => by simp [norm_smul,Real.norm_eq_abs]⟩

def oracle (z : Tuple 1) : ℤ := |z 0|

theorem accurate : Accurate line b oracle := by
  intro z _
  change |(↑|z 0| : ℝ) - ‖vec z‖| ≤ 1
  simp [EuclideanSpace.norm_eq,vec,Real.norm_eq_abs,Real.sqrt_sq_eq_abs]

/-- For the small equality cases use a single grid interval, B = R = 1.
    The final case exercises a nonzero exponent and 34 bisection rounds. -/
def exampleRun (u : Nat) (x y : ℤ) (a : Nat) (expected : Word 128) (grid : ℤ) (normOnly := false) :=
  let mem := fun p : Word 128 =>
    if i : p.toNat < 4 then encoded 128 x ⟨_,i⟩
    else if j : p.toNat-4 < 4 then encoded 128 y ⟨_,j⟩
    else match p.toNat with
      | 65 | 67 | 77 => 1
      | 68 => 128
      | 71 => word 128 u
      | _ => 1337
  let s : Machine 128 := .initial (fun i => match i.val with
    | 0 => 320
    | 2 => if normOnly then 437 else 439
    | 12 => 64
    | 13 => 0
    | 14 => 4
    | 15 => word 128 a
    | _ => 999) mem
  let p := if normOnly then normal else program
  let r := Tests.replay p.compile oracle (zeroMemory 128) (work 1 u + 100) s
  r.reason == .halted && r.calls == 1 && r.state.regs ABI.sp == 320 &&
    r.state.regs ABI.status == 1 && (r.state.mem 63).toInt == grid &&
    (if normOnly then r.state.regs ABI.result == 78 && r.state.mem 78 == expected
      else r.state.regs ABI.result == expected) &&
    (List.range 8).all (fun i => r.state.mem (word 128 i) == mem (word 128 i))

#guard exampleRun 0 (-2) (-2) 3 1 0
#guard exampleRun 0 (-2) 0 3 1 (-1)
#guard exampleRun 0 (-3) 0 3 0 (-1)
#guard exampleRun 0 (-3) 0 5 1 (-1)
#guard exampleRun 0 4 0 5 0 1
#guard exampleRun 0 (-3) 0 5 9 (-1) true
#guard exampleRun 1 (-1) 0 3 1 (-(2^31))

end NormANN.Source.Tests.Distance
