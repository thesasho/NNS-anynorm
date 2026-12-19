import NormANN.Source.Tests.Oracle
import NormANN.Source.Compiler.PortTransfer

namespace NormANN.Source.Tests.Oracle
open WordRam RamLang Port
set_option maxRecDepth 10000

def initial (m : DataMemory 16) (space : Nat) : Machine 16 :=
  .initial (fun i => match i.val with
    | 0 => 1000
    | 2 => word 16 (1000+space)
    | 12 => ptr
    | 13 => 0
    | 14 => negNine
    | 15 => 11
    | _ => 65535) m

def limits : Limits := ⟨1016,0,134,2⟩

theorem fit : program.Fits 16 := by
  constructor
  · decide
  · have h : (program.layout program.startPC).all (fun l => decide (l.frameWords < modulus 16)) :=
      by decide
    simpa only [List.all_eq_true,decide_eq_true_eq] using h

theorem machine (m : DataMemory 16) :
    ∃ t xs trace n,
      Runs program.compile demo.oracle demo.ρ demo.bits 0 limits (initial m 16) t ∧
      Port.Path program.compile demo 1016 true n (initial m 16) t trace xs ∧
      (requests xs).map (·.answer) = [-1,8] ∧ (requests xs).map (fun r => r.argument 0) = [0,-9] ∧
      t.regs ABI.status = 1 ∧ t.regs ABI.result = 18 ∧ t.regs ABI.sp = 1000 ∧
      Compiler.ApplicationMemory demo.stack (update m ptr negNine) t.mem := by
  obtain ⟨t,flow,out,xs,trace,n,⟨rfl,rfl,answers,inputs,_⟩,exit,app,path,_,_,runs⟩ :=
    Port.Contract.compiled (p := program) (e := demo) (s := initial m 16) (f := probe)
      (k := 0) (l := limits) (example_contract m) fit rfl (by decide) ⟨rfl,rfl,rfl,by unfold Region.Fits; decide⟩
      (by decide) rfl (by decide) (by decide) (by decide) (by
        rintro flow out log ⟨rfl,_,ans,_,safe⟩
        have count := congrArg List.length ans
        rw [List.length_map] at count
        exact ⟨trivial,safe,.inl count.le⟩)
  exact ⟨_,_,_,_,runs,path,answers,inputs,exit.1,exit.2.1,exit.2.2,app⟩

/-- Insufficient space for the entry takes the six-instruction failure path. -/
theorem short (m : DataMemory 16) :
    ∃ t, Exec program.compile demo.oracle demo.ρ demo.bits 0 limits (initial m 8) t 6 0 ∧
      t.regs ABI.status = 2 ∧ t.mem = m := by
  let e := {demo with stack := ⟨1000,8⟩}
  obtain ⟨t,path,status,mem⟩ := entry_exhausts (s := initial m 8) (f := probe) (e := e)
    fit rfl ⟨rfl,rfl,rfl,by unfold Region.Fits; decide⟩ (by decide)
  exact ⟨_,path.exec (l := limits) (k := 0) rfl (by decide) (by decide)
    (by simp [accesses]),status,mem⟩

def port := program.mark program.startPC
def swapped : NormANN.Program := {program.compile with ports := [17]}

example : program.compile.ports = [port] := rfl
example : isPort program.compile port := program.linked.marked
example : isPort program.compile 17 = false ∧ isPort program.compile 19 = false := by decide
example : isPort swapped port = false ∧ isPort swapped 17 := by decide
example : ¬ Linked program program.startPC program.failPC swapped := by
  intro h
  exact (by decide : swapped.ports ≠ [port]) h.ports

/-- Two calls enter the same norm body. The third enters combine. -/
example : (program.compile.code.toList.filterMap fun i => match i with
    | .call _ pc => some pc
    | _ => none) = [2,1,1,3].map (program.entries program.startPC) := by decide

/-- Independent concrete replay on dirty memory, with the two register values
    observed on each side of every marked instruction. -/
def replay (image : NormANN.Program) (space : Nat) := Id.run do
  let mut s := initial (fun _ => 65535) space
  let mut seen : List (Nat × ℤ) := []
  for i in [:135] do
    match tick image demo.oracle demo.ρ s with
    | .halt => return some (i+1, (s.regs ABI.status).toNat, (s.regs ABI.result).toNat,
        (s.regs ABI.sp).toNat, seen.reverse)
    | .fault _ => return none
    | .next t _ =>
      if isPort image s.pc then seen := ((s.regs 0).toNat,(t.regs 0).toInt) :: seen
      s := t
  return none

#guard replay program.compile 16 == some (134, 1, 18, 1000, [(10, -1), (10, 8)])
#guard replay program.compile 15 == some (84, 2, 8, 1009, [(10, -1), (10, 8)])
#guard replay swapped 16 == some (39, 0, 65535, 10, [])

end NormANN.Source.Tests.Oracle
