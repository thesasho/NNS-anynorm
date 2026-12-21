import RamLang.Compiler.Proofs.SimulationBase

namespace RamLang.Compiler
open WordRam ABI

/-- Compositional compiler contract at any linked statement boundary. The free
capacity is measured after the current frame, and extra is historical peak use. -/
def Implements (code : WordRam.Program registers) (rho : RandomMemory w)
    (frames entries : FunctionId → Nat) (exhausted : Nat) (stack : Region)
    (free : Nat) (stmt : Stmt) (locals : Locals w) (mem : DataMemory w)
    (flow : Flow w) (mem' : DataMemory w) (observed : List (Access w)) (work extra : Nat) : Prop :=
  ∀ base savedFP returnPC (s : State w registers),
    FrameState stack base locals savedFP returnPC mem s →
    free = stack.base+stack.size-(base+2+locals.length) → returnPC < modulus w →
    CodeAt code s.pc (lower frames entries exhausted s.pc stmt) →
    ∃ t trace, Fragment code rho stack base (base+2+locals.length+extra) savedFP returnPC
      (s.pc+size stmt) flow mem' observed work s t trace

variable {w free : Nat} {code : WordRam.Program registers} {rho : RandomMemory w}
  {frames entries : FunctionId → Nat} {exhausted : Nat} {stack : Region}
  {locals middle : Locals w} {mem mem₁ mem₂ : DataMemory w}
  {flow : Flow w} {log₁ log₂ : List (Access w)} {a b : Stmt} {n m extra₁ extra₂ : Nat}

/-- Empty source syntax consumes no target instruction. -/
theorem implements_skip : Implements code rho frames entries exhausted stack free .skip locals mem
    (.next locals) mem [] 0 0 := by
  intro base savedFP returnPC s hf hfree hret hc
  refine ⟨s,[],⟨.refl _,?_,rfl,?_,?_⟩⟩
  · exact ⟨by simp [size],hf⟩
  · simp [AccessPolicy.AllowsTrace]
  · exact StackBound.zero (hf.sp_le (by omega))

theorem implements_primitive {op : Primitive} {locals' : Locals w} {event : Option (Access w)}
    (he : op.eval rho locals mem = .ok (locals',mem₁,event)) (hsep : Separated stack event.toList) :
    Implements code rho frames entries exhausted stack free (.primitive op) locals mem
      (.next locals') mem₁ event.toList (primitive op).length 0 := by
  intro base savedFP returnPC s hf hfree hret hc
  obtain ⟨t,trace,hs,hpc,hf',hproj,hpol⟩ := primitive_steps he hsep hf hc
  refine ⟨t,trace,⟨hs,⟨hpc,hf'⟩,hproj,?_,primitive_stackBound hf hc (by omega)⟩⟩
  simpa only [Primitive.length he,Nat.add_zero] using! hpol

theorem implements_return {x : Atom} {v : Word w} (hx : x.eval locals = .ok v) :
    Implements code rho frames entries exhausted stack free (.ret x) locals mem (.returned v) mem []
      ((atom result x).length+epilogue.length) 0 := by
  intro base savedFP returnPC s hf hfree hret hc
  obtain ⟨t,trace,hs,hpc,hfp,hsp,hv,hl,hm,hproj,hpol⟩ := return_steps hx hf hret hc
  exact ⟨t,trace,⟨hs,⟨hpc,hfp,hsp,hv,hl,hm⟩,hproj,by simpa only [Nat.add_zero] using! hpol,return_stackBound hf hc (by omega)⟩⟩

/-- A false loop test takes the explicit loop-exit jump. -/
theorem implements_whileFalse {c : Condition} (htest : c.eval locals = .ok false) :
    Implements code rho frames entries exhausted stack free (.while c a) locals mem (.next locals) mem []
      (conditionCost c+2) 0 := by
  intro base savedFP returnPC s hf hfree hret hc
  let test := atom left c.left ++ atom right c.right
  let bodyPC := s.pc+test.length+2
  change CodeAt code s.pc ((test ++ [.branch c.comparison (.reg left) (.reg right) bodyPC,
    .jump (bodyPC+size a+1)]) ++ lower frames entries exhausted bodyPC a ++ [.jump s.pc]) at hc
  have hcond : CodeAt code s.pc (test ++ [.branch c.comparison (.reg left) (.reg right) bodyPC]) := by
    have hh := hc.prefix.prefix
    have hh' : CodeAt code s.pc ((test ++ [.branch c.comparison (.reg left) (.reg right) bodyPC]) ++
      [.jump (bodyPC+size a+1)]) := by simpa only [List.append_assoc] using! hh
    exact hh'.prefix
  obtain ⟨t,trace,hs,hpc,hf₁,hproj,hpol⟩ := condition_steps htest hf hcond
  have hjump : CodeAt code t.pc [.jump (bodyPC+size a+1)] := by
    rw [hpc]
    have hh := hc.prefix.prefix
    have hh' : CodeAt code s.pc ((test ++ [.branch c.comparison (.reg left) (.reg right) bodyPC]) ++
      [.jump (bodyPC+size a+1)]) := by simpa only [List.append_assoc] using! hh
    simpa only [conditionCost,test,List.length_append,List.length_singleton,Nat.add_assoc] using! hh'.suffix
  refine ⟨{t with pc := bodyPC+size a+1},trace,⟨?_,⟨?_,hf₁.pc _⟩,hproj,?_,?_⟩⟩
  · simpa [TargetRun,Nat.add_assoc] using! hs.trans (.cons (jump_step hjump) (.refl _))
  · simp only [size,bodyPC,test,List.length_append]; omega
  · simpa only [Nat.add_zero] using! hpol
  · have hh := StackBound.trans hs
      (condition_stackBound (top := base+2+locals.length+0) hcond hs (hf.sp_le (by omega)) (hf₁.sp_le (by omega)))
      (StackBound.single (jump_step hjump) (hf₁.sp_le (by omega)) (hf₁.sp_le (by omega)))
    simpa only [Nat.add_assoc] using! hh

/-- Final-address loop layout: a test, an exit jump, one body, and one back edge. -/
theorem while_parts {c : Condition} {pc : Nat}
    (hc : CodeAt code pc (lower frames entries exhausted pc (.while c a))) :
    CodeAt code pc ((atom left c.left ++ atom right c.right) ++
      [.branch c.comparison (.reg left) (.reg right) (pc+conditionCost c+2)]) ∧
    CodeAt code (pc+conditionCost c+2)
      (lower frames entries exhausted (pc+conditionCost c+2) a) ∧
    CodeAt code (pc+conditionCost c+2+size a) [.jump pc] := by
  let test := atom left c.left ++ atom right c.right
  have he : test.length = conditionCost c := by simp [test,conditionCost]
  change CodeAt code pc ((test ++ [.branch c.comparison (.reg left) (.reg right) (pc+test.length+2),
    .jump (pc+test.length+2+size a+1)]) ++
      lower frames entries exhausted (pc+test.length+2) a ++ [.jump pc]) at hc
  rw [he] at hc
  have hpre : CodeAt code pc ((test ++
      [.branch c.comparison (.reg left) (.reg right) (pc+conditionCost c+2)]) ++
        [.jump (pc+conditionCost c+2+size a+1)]) := by
    simpa only [List.append_assoc] using! hc.prefix.prefix
  refine ⟨hpre.prefix,?_,?_⟩
  · simpa only [List.length_append,List.length_cons,List.length_nil,he,Nat.add_assoc] using! hc.prefix.suffix
  · simpa only [List.length_append,List.length_cons,List.length_nil,he,lower_length,Nat.zero_add,Nat.reduceAdd,Nat.add_assoc] using! hc.suffix

variable {dst callee : Nat} {args : List Atom}

/-- Each call contains one checked setup followed by its saved continuation. -/
theorem call_parts {pc : Nat}
    (hc : CodeAt code pc (lower frames entries exhausted pc (.call dst callee args))) :
    CodeAt code pc (callSetup (frames callee) (entries callee) exhausted args) ∧
    CodeAt code (pc+(arguments 0 args).length+6) (spill dst result) := by
  have heq : lower frames entries exhausted pc (.call dst callee args) =
      callSetup (frames callee) (entries callee) exhausted args ++ spill dst result := by
    simp [lower,callSetup,guardCode,installCode,List.append_assoc]
  rw [heq] at hc
  refine ⟨hc.prefix,?_⟩
  have hlen : (callSetup (frames callee) (entries callee) exhausted args).length =
      (arguments 0 args).length+6 := by simp [callSetup,guardCode,installCode]
  simpa only [hlen,Nat.add_assoc] using! hc.suffix

end RamLang.Compiler
