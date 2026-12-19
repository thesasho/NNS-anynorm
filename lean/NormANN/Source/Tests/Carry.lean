import NormANN.Source.Compiler.CallSites
import NormANN.Source.Compiler.Stack
import NormANN.Source.Proof.Carry
import NormANN.Source.Tests.Frontend

/-! Transfer two calls to the common arithmetic helper through the ordinary stack ABI. -/
namespace NormANN.Source.Tests.Frontend
open RamLang RamLang.Compiler WordRam
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def mainFn := exampleProgram.functions[0]'(by decide)

theorem capacities : Stack.analyze exampleProgram = .ok #[21,14] := by rfl

theorem same_helper : exampleProgram.functions[1]? = some Carry.helper := by rfl

def twice (x y : Word w) :=
  Wide.carry (word w w) (Wide.carry (word w w) x y) y

theorem contract (hw : 0 < w) (rho : RandomMemory w) (x y : Word w) (mem : DataMemory w)
    {free : Nat} (space : 14 ≤ free) :
    Logic.Contract exampleProgram rho free mainFn.body [some x,some y,some (word w w),none,none]
      mem (fun flow out log => flow = .returned (twice x y) ∧ out = mem ∧ log = []) 184 14 := by
  let z := Wide.carry (word w w) x y
  obtain ⟨_,out₁,_,d₁,⟨rfl,hm₁,rfl⟩,t₁,_⟩ :=
    Carry.contract (program := exampleProgram) hw rho (free-14) x y mem
  obtain ⟨_,out₂,_,d₂,⟨rfl,hm₂,rfl⟩,t₂,_⟩ :=
    Carry.contract (program := exampleProgram) hw rho (free-14) z y mem
  subst out₁ out₂
  let a : Evaluation exampleProgram rho free (.call 3 1 [.local 0,.local 1,.local 2])
      [some x,some y,some (word w w),none,none] mem
      (.next [some x,some y,some (word w w),some z,none]) mem [] :=
    .call (values := [x,y,word w w]) same_helper rfl rfl space d₁ rfl
  let b : Evaluation exampleProgram rho free (.call 4 1 [.local 3,.local 1,.local 2])
      [some x,some y,some (word w w),some z,none] mem
      (.next [some x,some y,some (word w w),some z,some (twice x y)]) mem [] :=
    .call (values := [z,y,word w w]) same_helper rfl rfl space d₂ rfl
  let d : Evaluation exampleProgram rho free mainFn.body
      [some x,some y,some (word w w),none,none] mem
      (.returned (twice x y)) mem [] :=
    .sequence a (.sequence b (.ret rfl))
  refine Logic.Contract.ofEvaluation d ⟨rfl,rfl,rfl⟩ ?_ ?_
  · change (12 + 10 + instructions d₁) + (12 + 10 + instructions d₂ + 8) ≤ 184
    omega
  · exact (Stack.sufficient capacities d space).2

/-- For every dirty initial state with room for the 21 live words, the
    wrapper returns both calls' result and preserves all non-stack memory. -/
theorem machine (hw : 0 < w) (rho : RandomMemory w) (stack : Region)
    (s : WordRam.State w 16) (hc : compiled.Fits w) (hpc : s.pc = 0)
    (hsp : s.regs ABI.sp = word w stack.base)
    (hl : s.regs ABI.limit = word w (stack.base+stack.size))
    (hs : stack.Fits w) (space : 21 ≤ stack.size) (width : s.regs 14 = word w w) :
    ∃ n t trace, n ≤ 202 ∧ WordRam.TerminatesIn compiled.code rho s n t trace ∧
      t.regs ABI.status = word w 1 ∧ t.regs ABI.result = twice (s.regs 12) (s.regs 13) ∧
      ApplicationMemory stack s.mem t.mem ∧ ABI.projectTrace stack trace = [] ∧
      StackBound compiled.code rho s n (stack.base+21) := by
  let Q := fun (v : Word w) mem log =>
    v = twice (s.regs 12) (s.regs 13) ∧ mem = s.mem ∧ log = ([] : List (Access w))
  have h := contract hw rho (s.regs 12) (s.regs 13) s.mem
    (free := stack.size-7) (by omega)
  have src : Logic.Contract exampleProgram rho (stack.size-mainFn.frameSize) mainFn.body
      ((entryValues s mainFn.parameters.length).map some ++ List.replicate mainFn.locals.length none)
      s.mem (fun flow mem log => ∃ v, flow = .returned v ∧ Q v mem log ∧ Separated stack log)
      184 14 := by
    change Logic.Contract _ _ _ _ [some (s.regs 12),some (s.regs 13),some (s.regs 14),none,none] _ _ _ _
    rw [width]
    exact h.consequence (by
      rintro flow mem log ⟨rfl,rfl,rfl⟩
      exact ⟨_,rfl,⟨rfl,rfl,rfl⟩,by simp [Separated]⟩) le_rfl le_rfl
  obtain ⟨n,t,trace,_,_,_,bound,run,status,res,⟨rfl,rfl,rfl⟩,mem,proj,peak⟩ :=
    src.compiled (f := mainFn) (Q := Q) compiles hc rfl hpc hsp hl hs
      (show 7 ≤ stack.size by omega)
  exact ⟨n,t,trace,bound,run,status,res,mem,proj,
    peak.mono (by change stack.base + 7 + 14 ≤ _; omega)⟩

/-- One word less reaches the checked exhaustion halt before the first
    helper can write its frame. The caller's seven-word frame fits. -/
theorem short_stack (rho : RandomMemory w) (stack : Region)
    (s : WordRam.State w 16) (hc : compiled.Fits w) (hpc : s.pc = 0)
    (hsp : s.regs ABI.sp = word w stack.base)
    (hl : s.regs ABI.limit = word w (stack.base+stack.size))
    (hs : stack.Fits w) (space : stack.size = 20) :
    ∃ t trace, WordRam.TerminatesIn compiled.code rho s 20 t trace ∧
      t.regs ABI.status = word w 2 ∧ ApplicationMemory stack s.mem t.mem ∧
      ABI.projectTrace stack trace = [] ∧ StackBound compiled.code rho s 20 (stack.base+7) := by
  have insufficient : stack.size-mainFn.frameSize < Carry.helper.frameSize := by
    change stack.size - 7 < 14
    omega
  let d : Evaluation exampleProgram rho (stack.size-mainFn.frameSize) mainFn.body
      ((entryValues s mainFn.parameters.length).map some ++ List.replicate mainFn.locals.length none)
      s.mem .exhausted s.mem [] :=
    .sequenceStop (.callExhausts (values := [s.regs 12,s.regs 13,s.regs 14])
      same_helper rfl rfl (by change 3 < 5; decide) insufficient) (by trivial)
  exact compiled_body_exhausts compiles hc rfl hpc hsp hl hs (show 7 ≤ stack.size by omega)
    d (by simp [Separated])

end NormANN.Source.Tests.Frontend
