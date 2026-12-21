import NormANN.Source.Compiler.PortStub

/-! The control cases follow RamLang.Compiler.Proofs.Simulation, with Path
    composition retaining the interleaved request trace. -/
namespace NormANN.Source.Port
open WordRam RamLang RamLang.Compiler RamLang.ABI

def Implements (p : NormANN.Program) (e : Env d w)
    (frames entries : FunctionId → Nat) (exhausted free : Nat) (stmt : Stmt)
    (locals : Locals w) (mem : DataMemory w) (flow : Flow w) (mem' : DataMemory w)
    (observed : Log d w) (work extra : Nat) : Prop :=
  ∀ base savedFP returnPC (s : Machine w),
    FrameState e.stack base locals savedFP returnPC mem s →
    free = e.stack.base+e.stack.size-(base+2+locals.length) → returnPC < modulus w →
    CodeAt p.code s.pc (lower frames entries exhausted s.pc stmt) →
    ∃ t trace, Fragment p e base (base+2+locals.length+extra) savedFP returnPC
      (s.pc+size stmt) flow mem' observed work s t trace

variable {d w free : Nat} {p : NormANN.Program} {e : Env d w}
  {frames entries : FunctionId → Nat} {exhausted : Nat}
  {locals middle : Locals w} {mem mem₁ mem₂ : DataMemory w}
  {flow : Flow w} {log₁ log₂ : Log d w} {a b : Stmt} {n m extra₁ extra₂ : Nat}

theorem lift_plain {log : List (Access w)}
    (h : Compiler.Implements p.code e.ρ frames entries exhausted e.stack free
      a locals mem flow mem₁ log n extra₁) (hf : halted flow = false) :
    Implements p e frames entries exhausted free a locals mem flow mem₁ (ordinary d log) n extra₁ := by
  intro base savedFP returnPC s hframe hfree hret hc
  obtain ⟨t,trace,ht⟩ := h base savedFP returnPC s hframe hfree hret hc
  refine ⟨t,trace,?_,ht.post,ht.policy⟩
  rw [← ht.projection,hf]
  apply Path.plain _ ht.stackBound
  cases flow with
  | next | returned => exact ht.execution
  | exhausted => contradiction

theorem Path.jump {s t : Machine w} {trace : List (Access w)} {top pc : Nat}
    (h : Path p e top false n s t trace log₁) (hc : CodeAt p.code t.pc [.jump pc]) :
    Path p e top false (n+1) s {t with pc} trace log₁ := by
  have hstep := jump_step (rho := e.ρ) hc
  have ht : Path p e top false 1 t {t with pc} [] [] :=
    .next hstep (.inl h.finish) (.done h.finish)
  simpa only [List.append_nil] using! h.trans ht

/-- Sequencing combines exact work by addition and stack peaks by maximum. -/
theorem implements_sequence
    (ha : Implements p e frames entries exhausted free a locals mem (.next middle) mem₁ log₁ n extra₁)
    (hb : Implements p e frames entries exhausted free b middle mem₁ flow mem₂ log₂ m extra₂)
    (hlen : middle.length = locals.length) :
    Implements p e frames entries exhausted free (.seq a b) locals mem flow mem₂
      (log₁++log₂) (n+m) (max extra₁ extra₂) := by
  intro base savedFP returnPC s hf hfree hret hc
  obtain ⟨t,trace₁,h₁⟩ := ha base savedFP returnPC s hf hfree hret hc.prefix
  obtain ⟨hpc₁,hf₁⟩ := h₁.post
  obtain ⟨u,trace₂,h₂⟩ := hb base savedFP returnPC t hf₁ (by simpa only [hlen] using! hfree) hret (by
    rw [hpc₁]; simpa only [lower_length] using! hc.suffix)
  refine ⟨u,trace₁++trace₂,⟨?_,?_,?_⟩⟩
  · exact (h₁.execution.mono (by omega)).trans (h₂.execution.mono (by omega))
  · have he : s.pc+size (.seq a b) = t.pc+size b := by rw [hpc₁]; simp [size,Nat.add_assoc]
    rw [he]; exact h₂.post
  · exact (AccessPolicy.allowsTrace_append _).mpr
      ⟨framePolicy_mono (Nat.le_refl _) (by omega) h₁.policy,
       framePolicy_mono (Nat.le_refl _) (by omega) h₂.policy⟩

/-- Early return and exhaustion discard the remaining structured continuation. -/
theorem implements_sequenceStop (hs : flow.stops)
    (ha : Implements p e frames entries exhausted free a locals mem flow mem₁ log₁ n extra₁) :
    Implements p e frames entries exhausted free (.seq a b) locals mem flow mem₁ log₁ n extra₁ := by
  intro base savedFP returnPC s hf hfree hret hc
  obtain ⟨t,trace,h⟩ := ha base savedFP returnPC s hf hfree hret hc.prefix
  exact ⟨t,trace,⟨h.execution,h.post.changeEnd hs _,h.policy⟩⟩

/-- Conditional true branches jump directly to the emitted yes body. -/
theorem implements_ifTrue {c : Condition} (htest : c.eval locals = .ok true)
    (ha : Implements p e frames entries exhausted free a locals mem flow mem₁ log₁ n extra₁) :
    Implements p e frames entries exhausted free (.ite c a b) locals mem flow mem₁ log₁
      (conditionCost c+1+n) extra₁ := by
  intro base savedFP returnPC s hf hfree hret hc
  let test := atom left c.left ++ atom right c.right
  let noPC := s.pc+test.length+1
  let yesPC := noPC+size b+1
  change CodeAt p.code s.pc (((test ++ [.branch c.comparison (.reg left) (.reg right) yesPC]) ++
    lower frames entries exhausted noPC b ++ [.jump (yesPC+size a)]) ++
    lower frames entries exhausted yesPC a) at hc
  obtain ⟨t,trace₁,hs,hpc,hf₁,hproj,hpol⟩ := condition_steps htest hf hc.prefix.prefix.prefix
  simp at hpc
  have hyes : CodeAt p.code t.pc (lower frames entries exhausted t.pc a) := by
    rw [hpc]
    have he : s.pc + ((test ++ [Instr.branch c.comparison (.reg left) (.reg right) yesPC]) ++
        lower frames entries exhausted noPC b ++ [Instr.jump (yesPC+size a)]).length = yesPC := by
      simp only [List.length_append,List.length_cons,List.length_nil,lower_length]
      dsimp [yesPC,noPC]
      omega
    simpa only [he] using! hc.suffix
  obtain ⟨u,trace₂,h₂⟩ := ha base savedFP returnPC t hf₁ hfree hret hyes
  refine ⟨u,trace₁++trace₂,?_,?_,?_⟩
  · exact (Path.silent hs (condition_stackBound hc.prefix.prefix.prefix hs
      (hf.sp_le (by omega)) (hf₁.sp_le (by omega))) hproj).trans h₂.execution
  · have he : s.pc+size (.ite c a b) = t.pc+size a := by
      rw [hpc]; simp only [size,test,yesPC,noPC,List.length_append]; omega
    rw [he]; exact h₂.post
  · exact (AccessPolicy.allowsTrace_append _).mpr
      ⟨framePolicy_mono (Nat.le_refl _) (by omega) hpol,h₂.policy⟩

/-- False branches pay their trailing jump only when they continue normally. -/
theorem implements_ifFalse {c : Condition} (htest : c.eval locals = .ok false)
    (hb : Implements p e frames entries exhausted free b locals mem flow mem₁ log₁ n extra₁) :
    Implements p e frames entries exhausted free (.ite c a b) locals mem flow mem₁ log₁
      (conditionCost c+1+n+(if flow.continues then 1 else 0)) extra₁ := by
  intro base savedFP returnPC s hf hfree hret hc
  let test := atom left c.left ++ atom right c.right
  let noPC := s.pc+test.length+1
  let yesPC := noPC+size b+1
  change CodeAt p.code s.pc (((test ++ [.branch c.comparison (.reg left) (.reg right) yesPC]) ++
    lower frames entries exhausted noPC b ++ [.jump (yesPC+size a)]) ++
    lower frames entries exhausted yesPC a) at hc
  obtain ⟨t,trace₁,hs,hpc,hf₁,hproj,hpol⟩ := condition_steps htest hf hc.prefix.prefix.prefix
  simp at hpc
  have htpc : t.pc = noPC := by simpa [noPC,test,conditionCost] using! hpc
  have hno : CodeAt p.code t.pc (lower frames entries exhausted t.pc b) := by
    rw [htpc]
    simpa only [List.length_append,List.length_singleton,Nat.add_assoc] using! hc.prefix.prefix.suffix
  obtain ⟨u,trace₂,h₂⟩ := hb base savedFP returnPC t hf₁ hfree hret hno
  have hpref := (Path.silent (p := p) (e := e) hs
    (condition_stackBound hc.prefix.prefix.prefix hs
      (hf.sp_le (by omega)) (hf₁.sp_le (by omega))) hproj).trans h₂.execution
  have hpolicy : (framePolicy e.stack base (base+2+locals.length+extra₁)).AllowsTrace (trace₁++trace₂) :=
    (AccessPolicy.allowsTrace_append _).mpr ⟨framePolicy_mono (Nat.le_refl _) (by omega) hpol,h₂.policy⟩
  cases flow with
  | next out =>
    obtain ⟨hupc,huframe⟩ := h₂.post
    have hjump : CodeAt p.code u.pc [.jump (yesPC+size a)] := by
      rw [hupc,htpc]
      simpa only [List.length_append,List.length_singleton,lower_length,noPC,Nat.add_assoc] using! hc.prefix.suffix
    refine ⟨{u with pc := yesPC+size a},trace₁++trace₂,?_,⟨?_,huframe.pc _⟩,hpolicy⟩
    · exact hpref.jump hjump
    · simp only [size,yesPC,noPC,test,List.length_append]; omega
  | returned _ | exhausted =>
    exact ⟨u,trace₁++trace₂,hpref,h₂.post,hpolicy⟩

/-- A continuing loop iteration charges its test and back edge before the tail. -/
theorem implements_whileContinue {c : Condition} (htest : c.eval locals = .ok true)
    (ha : Implements p e frames entries exhausted free a locals mem (.next middle) mem₁ log₁ n extra₁)
    (hb : Implements p e frames entries exhausted free (.while c a) middle mem₁ flow mem₂ log₂ m extra₂)
    (hlen : middle.length = locals.length) :
    Implements p e frames entries exhausted free (.while c a) locals mem flow mem₂ (log₁++log₂)
      (conditionCost c+2+n+m) (max extra₁ extra₂) := by
  intro base savedFP returnPC s hf hfree hret hc
  obtain ⟨htestCode,hbodyCode,hbackCode⟩ := while_parts hc
  obtain ⟨t,trace₁,hs,hpc,hf₁,hproj,hpol⟩ := condition_steps htest hf htestCode
  simp at hpc
  obtain ⟨u,trace₂,h₂⟩ := ha base savedFP returnPC t hf₁ hfree hret (by rw [hpc]; exact hbodyCode)
  obtain ⟨hupc,huframe⟩ := h₂.post
  have hjump : CodeAt p.code u.pc [.jump s.pc] := by rw [hupc,hpc]; exact hbackCode
  let v : State w registers := {u with pc := s.pc}
  obtain ⟨z,trace₃,h₃⟩ := hb base savedFP returnPC v (huframe.pc _) (by simpa only [hlen] using! hfree) hret hc
  let top := base+2+locals.length+max extra₁ extra₂
  have hpref : Path p e top false (conditionCost c+2+n) s v (trace₁++trace₂) log₁ := by
    have ht := Path.silent (p := p) (e := e) (top := top) hs
      (condition_stackBound htestCode hs (hf.sp_le (by unfold top; omega))
        (hf₁.sp_le (by unfold top; omega))) hproj
    have hh := (ht.trans (h₂.execution.mono (by unfold top; omega))).jump hjump
    rw [show conditionCost c+1+n+1 = conditionCost c+2+n by omega] at hh
    exact hh
  refine ⟨z,(trace₁++trace₂)++trace₃,hpref.trans (h₃.execution.mono (by unfold top; omega)),h₃.post,?_⟩
  · exact (AccessPolicy.allowsTrace_append _).mpr
      ⟨(AccessPolicy.allowsTrace_append _).mpr
        ⟨framePolicy_mono (Nat.le_refl _) (by omega) hpol,
          framePolicy_mono (Nat.le_refl _) (by omega) h₂.policy⟩,
        framePolicy_mono (Nat.le_refl _) (by omega) h₃.policy⟩

/-- Early exit inside a loop bypasses the loop's back edge. -/
theorem implements_whileStop {c : Condition} (htest : c.eval locals = .ok true) (hstop : flow.stops)
    (ha : Implements p e frames entries exhausted free a locals mem flow mem₁ log₁ n extra₁) :
    Implements p e frames entries exhausted free (.while c a) locals mem flow mem₁ log₁
      (conditionCost c+1+n) extra₁ := by
  intro base savedFP returnPC s hf hfree hret hc
  obtain ⟨htestCode,hbodyCode,_⟩ := while_parts hc
  obtain ⟨t,trace₁,hs,hpc,hf₁,hproj,hpol⟩ := condition_steps htest hf htestCode
  simp at hpc
  obtain ⟨u,trace₂,h₂⟩ := ha base savedFP returnPC t hf₁ hfree hret (by rw [hpc]; exact hbodyCode)
  refine ⟨u,trace₁++trace₂,?_,h₂.post.changeEnd hstop _,?_⟩
  · exact (Path.silent hs (condition_stackBound htestCode hs
      (hf.sp_le (by omega)) (hf₁.sp_le (by omega))) hproj).trans h₂.execution
  · exact (AccessPolicy.allowsTrace_append _).mpr
      ⟨framePolicy_mono (Nat.le_refl _) (by omega) hpol,h₂.policy⟩

end NormANN.Source.Port
