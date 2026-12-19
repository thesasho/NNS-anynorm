import NormANN.Source.Proof.Context
import NormANN.Source.Compiler.PortTransfer

namespace NormANN.Source.Tests.Parameters
open WordRam RamLang Port Sizing

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

def program := Port.link Algorithm.sizing "retained_size"

theorem library : Library program := ⟨rfl,rfl,rfl,rfl,rfl⟩
theorem stack : Stack.analyze program.table = .ok #[14,3,5,5,8,65] := by rfl

theorem fits (s : Shape) (hs : s.Room) : program.Fits s.w := by
  have h : 1024 < modulus s.w := by
    have := (Nat.lt_two_pow_self (n := s.w))
    have := s.bit_pos
    unfold Shape.Room at hs
    unfold modulus
    omega
  have size : program.compile.code.size ≤ 1024 := by decide
  have frames : (program.layout program.startPC).all (fun l => decide (l.frameWords ≤ 1024)) := by decide
  exact ⟨size.trans_lt h,fun l hl => (of_decide_eq_true (List.all_eq_true.mp frames l hl)).trans_lt h⟩

theorem machine (s : Shape) (hs : s.Room) (e : Port.Env s.d s.w) {t : Machine s.w}
    {l : Limits} {k c : Nat} (start : Start e t) (arg : t.regs 12 = word s.w c)
    (input : Inputs s (word s.w c) t.mem) (room : 65 ≤ e.stack.size)
    (lo : k ≤ c) (sep : c+14 ≤ e.stack.base) (hi : e.stack.base+e.stack.size ≤ e.words)
    (words : e.words = l.words) (time : 14+Sizing.work s ≤ l.steps) :
    ∃ u, Runs program.compile e.oracle e.ρ e.bits k l t u ∧
      u.regs ABI.result = word s.w s.keep ∧ u.regs ABI.sp = word s.w e.stack.base ∧
      Compiler.ApplicationMemory e.stack (writeFields (word s.w c) 5 (fields s) t.mem) u.mem := by
  have h := Sizing.contract (free := e.stack.size-57) library hs e input (by omega)
  have locals : params t retainedSize = some (word s.w c) :: List.replicate 54 none := by
    rw [←arg]; rfl
  rw [←locals] at h
  obtain ⟨u,_,_,_,_,_,⟨rfl,rfl,rfl⟩,out,app,_,_,_,runs⟩ :=
    h.compiled (fits s hs) rfl (by decide) start (show 57 ≤ _ by omega)
      words (k := k) (by omega) hi time (by
        rintro _ _ _ ⟨rfl,rfl,rfl⟩
        exact ⟨trivial,Sizing.safe lo (by omega) (words ▸ e.fit) sep,.inl (by simp)⟩)
  exact ⟨u,runs,out.2.1,out.2.2,app⟩

/-- These small concrete executions fit in 1024 bits. The symbolic theorem
    above handles every admissible shape, including unbounded widths. -/
def test (n d k : Nat) : Bool :=
  let mem : DataMemory 1024 := fun a => word 1024 ([n,d,k,1,1024][a.toNat]?.getD 9999)
  let start : Machine 1024 := .initial (fun i => word 1024 (match i.val with
    | 0 => 14
    | 2 => 79
    | 12 => 0
    | _ => 9999)) mem
  let out := WordRam.run program.compile.code (zeroMemory 1024) 5000 start
  let expect := [n,d,k,1,1024,retained n d k,levels d,digits d k,height n,copies n k,
    trialCap k,sampleWords d k,treeWords n d k,radius d k]
  out.reason == .halted && out.state.regs ABI.status == 1 && out.state.regs ABI.sp == 14 &&
    (out.state.regs ABI.result).toNat == retained n d k &&
    (List.range 14).all fun i => (out.state.mem (word 1024 i)).toNat == expect[i]?.getD 0

#guard test 1 1 2
#guard [3,4,5,7,8,9,15,16,17].all (fun n => test n n 2 && test n 1 3 && test 1 n 7)

end NormANN.Source.Tests.Parameters
