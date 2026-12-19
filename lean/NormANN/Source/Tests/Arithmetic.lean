import NormANN.Source.Tests.Replay
import NormANN.Source.Compiler.PortLink
import NormANN.Source.Proof.Decode
import NormANN.Source.Proof.Division

namespace NormANN.Source.Tests.Wide
open WordRam RamLang Source.Arithmetic NormANN.Wide

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

def program := Port.link Algorithm.arithmetic "wide_div"

theorem library : Library program :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem capacities : Stack.analyze program.table =
    .ok #[14,3,5,5,8,65,16,31,46,39,33,41,42,45] := by rfl

/-- Decode both endpoints, perform an in-place subtraction, take the
    absolute value in place and compare against a separate slice. -/
def fixture := ram_module Examples after Algorithm.arithmetic {
  fn magnitude(dst, ptr, precision, width) {
    wide_input(dst, ptr, width);
    wide_unit(dst + 5, precision, width);
    wide_linear(dst, dst, 1, dst + 5, 0 - 1);
    wide_abs(dst, dst, width);
    return wide_max(dst + 10, dst, dst + 5, width);
  }
}

def magnitude := Port.link fixture "magnitude"

def run (p : Port.Program) (capacity : Nat) (a b c z : Word w) (mem : DataMemory w) :=
  let s : Machine w := .initial (fun i => match i.val with
    | 0 => word w 128
    | 2 => word w (128+capacity)
    | 12 => a
    | 13 => b
    | 14 => c
    | 15 => z
    | _ => word w 1337) mem
  Tests.replay p.compile (d := 1) (fun _ => 0) (zeroMemory w) 10000 s

def checkDivision (w : Nat) (x y : ℤ) : Bool :=
  let mem := fun a : Word w => if a.toNat == 0 then BitVec.ofInt w x
    else if a.toNat == 5 then BitVec.ofInt w y else 0
  let r := run program 45 0 5 4 (word w w) mem
  r.reason == .halted && r.state.regs ABI.status == 1 && r.state.regs ABI.sp == 128 &&
    (r.state.regs ABI.result).toInt == x/y && (List.range 10).all
      (fun i => r.state.mem (word w i) == mem (word w i))

def checkDecode (w : Nat) (z : ℤ) : Bool :=
  let width := word w w
  let digits := encoded w z
  let mem := fun a : Word w => if h : a.toNat < 4 then digits ⟨_,h⟩ else 777
  let r := run magnitude 100 16 0 width width mem
  let unit := scaleInput width width
  let value := absWord width (input width digits - unit)
  let atAddr := fun (o : Nat) (x : Digits w) =>
    (List.finRange 5).all fun i => r.state.mem (word w (o+i.val)) == x i
  r.reason == .halted && r.state.regs ABI.status == 1 && r.state.regs ABI.result == 26 &&
    atAddr 16 value && atAddr 21 unit && atAddr 26 (maxWord width value unit)

/-- The mathematical representation does not lose either signed endpoint. -/
example (h : Cap w u) (z : ℤ) (hz : |z| = 2^(2*w)) :
    Rep u 1 (input (word w w) (encoded w z)) z := Rep.coord h hz.le

#guard [16,17].all fun w => [-16,-7,-1,0,1,6,7,16].all fun x =>
  [1,2,3,5].all fun y => checkDivision w x y

#guard [16,17].all fun w => [0,1,-1,2^w,2^(2*w),-(2^(2*w))].all fun z => checkDecode w z

end NormANN.Source.Tests.Wide
