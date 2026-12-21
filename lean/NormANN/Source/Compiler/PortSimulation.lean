import NormANN.Source.Compiler.PortControl

/-! Call setup and spilling use the templates proved in RamLang.Compiler.Proofs.CallSimulation.
    Both the external and ordinary calls go through the same simulation lemma. -/
namespace NormANN.Source.Port
open WordRam RamLang RamLang.Compiler RamLang.ABI

variable {d w free n extra dst callee : Nat} {image : NormANN.Program} {e : Env d w}
  {frames entries : FunctionId → Nat} {exhausted : Nat}
  {locals locals' : Locals w} {mem mem' : DataMemory w} {log : Log d w}
  {args : List Atom} {values : List (Word w)} {f : RamLang.Function} {value : Word w}

/-- Insufficient capacity reaches the shared error halt before any argument or
callee header write, retaining the caller and all earlier application effects. -/
theorem implements_callExhausts
    (hframe : frames callee = f.frameSize) (hframefit : f.frameSize < modulus w)
    (herror : CodeAt image.code exhausted errorCode) (hu : isPort image (exhausted+1) = false)
    (hshort : free < f.frameSize) :
    Implements image e frames entries exhausted free (.call dst callee args) locals mem
      .exhausted mem [] 4 0 := by
  intro base savedFP returnPC s hf hfree hret hc
  obtain ⟨hsetup,_⟩ := call_parts hc
  have hguard : CodeAt image.code s.pc (guardCode f.frameSize exhausted) := by
    rw [hframe] at hsetup
    exact hsetup.prefix.prefix.prefix
  have hs := guard_exhausted (rho := e.ρ) hguard herror hf.stackPointer hf.stackLimit
    hf.frameUpper hf.stackFits hframefit (by omega)
  have hpc := guard_decision hf.stackPointer hf.stackLimit hf.frameUpper hf.stackFits
    hframefit (exhausted := exhausted)
  rw [ite_eq_left (by omega)] at hpc
  refine ⟨_,[],Path.terminal hs (exhausted_stackBound hguard herror hf.stackPointer hf.stackLimit
    hf.frameUpper hf.stackFits hframefit (by omega) (hf.sp_le (by omega))) ?_,?_,?_⟩
  · simpa only [State.put,hpc] using! hu
  · exact ⟨by simp [State.put],hf.applicationMemory⟩
  · simp [AccessPolicy.AllowsTrace]

def Callee (image : NormANN.Program) (e : Env d w) (pc free : Nat) (f : RamLang.Function)
    (values : List (Word w)) (mem : DataMemory w) (flow : Flow w)
    (mem' : DataMemory w) (log : Log d w) (n extra : Nat) : Prop :=
  let slots := values.map some ++ List.replicate f.locals.length none
  ∀ base savedFP returnPC (s : Machine w),
    FrameState e.stack base slots savedFP returnPC mem s →
    free = e.stack.base+e.stack.size-(base+2+slots.length) → returnPC < modulus w →
    s.pc = pc+2 →
    ∃ t trace, Fragment image e base (base+2+slots.length+extra) savedFP returnPC
      (s.pc+size f.body) flow mem' log n s t trace

theorem ordinary_callee {flow : Flow w}
    (hc : CodeAt image.code (entries callee)
      (prologue ++ lower frames entries exhausted (entries callee+2) f.body))
    (h : Implements image e frames entries exhausted free f.body
      (values.map some ++ List.replicate f.locals.length none) mem flow mem' log n extra) :
    Callee image e (entries callee) free f values mem flow mem' log n extra := by
  intro base savedFP returnPC s hf hfree hret hpc
  exact h base savedFP returnPC s hf hfree hret (by rw [hpc]; exact hc.suffix)

/-- A body returning from an ordinary call reconstructs its suspended caller,
then spills the result into the checked destination slot. -/
theorem implements_call
    (hframe : frames callee = f.frameSize)
    (hentry : CodeAt image.code (entries callee)
      prologue)
    (hcodefit : image.code.size < modulus w)
    (he : args.mapM (Atom.eval locals) = .ok values) (harity : values.length = f.parameters.length)
    (hspace : f.frameSize ≤ free) (hw : writeLocal locals dst value = .ok locals')
    (hbody : Callee image e (entries callee) (free-f.frameSize) f values
      mem (.returned value) mem' log n extra) :
    Implements image e frames entries exhausted free (.call dst callee args) locals mem
      (.next locals') mem' log ((arguments 0 args).length+10+n) (f.frameSize+extra) := by
  intro base savedFP returnPC s hf hfree hret hc
  obtain ⟨hsetup,hspill⟩ := call_parts hc
  rw [hframe] at hsetup
  have hslots : 2+(values.map some ++ List.replicate f.locals.length (none : Option (Word w))).length = f.frameSize := by
    simp [Function.frameSize,Function.slots,harity]
  have hcapacity : base+2+locals.length+f.frameSize ≤ e.stack.base+e.stack.size := by
    have := hf.frameUpper
    omega
  obtain ⟨t,trace₁,hsetupSteps,htpc,hcallee,hprojSetup,hpolSetup,hbelowSetup⟩ :=
    call_setup (rho := e.ρ) he harity hf hcapacity hsetup hentry
  have hreturn : s.pc+(arguments 0 args).length+6 < modulus w := hspill.address_fits hcodefit
  obtain ⟨u,trace₂,h₂⟩ := hbody (base+2+locals.length) (word w base)
    (s.pc+(arguments 0 args).length+6) t hcallee (by omega) hreturn htpc
  obtain ⟨hupc,hufp,husp,huv,hulimit,huapp⟩ := h₂.post
  have hcaller : FrameState e.stack base locals savedFP returnPC mem' u := by
    apply restore_caller hf hufp husp hulimit huapp
    intro a ha hbelow
    exact (h₂.execution.preserves h₂.policy ha hbelow).trans (hbelowSetup a hbelow)
  obtain ⟨hd,rfl⟩ := writeLocal_ok hw
  have hresult : FrameState e.stack base (locals.set dst (some value)) savedFP returnPC mem'
      (afterSave (2+dst) result u) := hcaller.spill hd huv (by decide)
  have hspillCode : CodeAt image.code u.pc (spill dst result) := by rw [hupc]; exact hspill
  let top := base+2+locals.length+(f.frameSize+extra)
  have setup := Path.silent (p := image) (e := e) (top := top) hsetupSteps
    ((call_setup_stackBound hsetup hentry hf.stackPointer hf.stackLimit hcapacity hf.stackFits).mono
      (by unfold top; omega)) hprojSetup
  have body := h₂.execution.mono (top' := top) (by unfold top; omega)
  have spillPath := Path.silent (p := image) (e := e) (top := top) (spill_steps hspillCode)
    (quiet_stackBound hspillCode (quiet_spill dst result) (hcaller.sp_le (by unfold top; omega)))
    (spill_project hcaller hd)
  have hsteps := (setup.trans body).trans spillPath
  refine ⟨_,(trace₁++trace₂)++saveTrace (2+dst) result u,?_,⟨?_,hresult⟩,?_⟩
  · have hn : ((arguments 0 args).length+8+n)+2 = (arguments 0 args).length+10+n := by omega
    simpa only [hn,List.nil_append,List.append_nil] using! hsteps
  · rw [afterSave_pc,hupc]
    simp only [size]
    omega
  · apply (AccessPolicy.allowsTrace_append _).mpr
    refine ⟨(AccessPolicy.allowsTrace_append _).mpr ⟨?_,?_⟩,?_⟩
    · exact framePolicy_mono (Nat.le_refl _) (by omega) hpolSetup
    · exact framePolicy_mono (by omega) (by omega) h₂.policy
    · exact framePolicy_mono (Nat.le_refl _) (by omega) (spill_policy hcaller hd)

/-- Exhaustion in a callee keeps all partial effects and halts without unwinding. -/
theorem implements_callBodyExhausts
    (hframe : frames callee = f.frameSize)
    (hentry : CodeAt image.code (entries callee)
      prologue)
    (hcodefit : image.code.size < modulus w)
    (he : args.mapM (Atom.eval locals) = .ok values) (harity : values.length = f.parameters.length)
    (hspace : f.frameSize ≤ free)
    (hbody : Callee image e (entries callee) (free-f.frameSize) f values
      mem .exhausted mem' log n extra) :
    Implements image e frames entries exhausted free (.call dst callee args) locals mem
      .exhausted mem' log ((arguments 0 args).length+8+n) (f.frameSize+extra) := by
  intro base savedFP returnPC s hf hfree hret hc
  obtain ⟨hsetup,hspill⟩ := call_parts hc
  rw [hframe] at hsetup
  have hslots : 2+(values.map some ++ List.replicate f.locals.length (none : Option (Word w))).length = f.frameSize := by
    simp [Function.frameSize,Function.slots,harity]
  have hcapacity : base+2+locals.length+f.frameSize ≤ e.stack.base+e.stack.size := by
    have := hf.frameUpper
    omega
  obtain ⟨t,trace₁,hsetupSteps,htpc,hcallee,hprojSetup,hpolSetup,_⟩ :=
    call_setup (rho := e.ρ) he harity hf hcapacity hsetup hentry
  have hreturn : s.pc+(arguments 0 args).length+6 < modulus w := hspill.address_fits hcodefit
  obtain ⟨u,trace₂,h₂⟩ := hbody (base+2+locals.length) (word w base)
    (s.pc+(arguments 0 args).length+6) t hcallee (by omega) hreturn htpc
  refine ⟨u,trace₁++trace₂,?_,h₂.post,?_⟩
  · exact (Path.silent hsetupSteps ((call_setup_stackBound hsetup hentry hf.stackPointer
      hf.stackLimit hcapacity hf.stackFits).mono (by omega)) hprojSetup).trans
        (h₂.execution.mono (by omega))
  · exact (AccessPolicy.allowsTrace_append _).mpr
      ⟨framePolicy_mono (Nat.le_refl _) (by omega) hpolSetup,
        framePolicy_mono (by omega) (by omega) h₂.policy⟩

theorem simulation {p : Program} {stmt : Stmt} {flow : Flow w} {pc : Nat}
    (linked : Linked p pc exhausted image) (fit : p.FitsAt pc image w)
    (run : Eval p e free stmt locals mem flow mem' log n extra)
    (sep : Separated e.stack (accesses log)) :
    Implements image e p.frames (p.entries pc) exhausted free stmt locals mem flow mem' log n extra := by
  induction run with
  | skip => exact lift_plain Compiler.implements_skip rfl
  | primitive he =>
    rw [accesses_ordinary] at sep
    exact lift_plain (Compiler.implements_primitive he sep) rfl
  | sequence a _ ia ib =>
    rw [accesses_append,separated_append] at sep
    exact implements_sequence (ia sep.1) (ib sep.2) a.length
  | sequenceStop _ stop ih => exact implements_sequenceStop stop (ih sep)
  | ifTrue test _ ih => exact implements_ifTrue test (ih sep)
  | ifFalse test _ ih => exact implements_ifFalse test (ih sep)
  | whileFalse test => exact lift_plain (Compiler.implements_whileFalse test) rfl
  | whileContinue test body _ ia ib =>
    rw [accesses_append,separated_append] at sep
    exact implements_whileContinue test (ia sep.1) (ib sep.2) body.length
  | whileStop test _ stop ih => exact implements_whileStop test stop (ih sep)
  | call lookup regular arguments arity room _ assign ih =>
    obtain ⟨hf,_,hc⟩ := linked.body lookup
    rw [bodyCode,ite_eq_right regular] at hc
    exact implements_call hf hc.prefix fit.1 arguments arity room assign (ordinary_callee hc (ih sep))
  | @norm _ _ ptr _ _ _ _ argument room valid assign =>
    obtain ⟨hf,_,hc⟩ := linked.body p.external
    rw [bodyCode,ite_eq_left rfl] at hc
    refine implements_call (extra := 0) (values := [ptr]) hf hc.prefix fit.1 ?_ rfl room assign ?_
    · simp [List.mapM,List.mapM.loop,argument,bind,Except.bind,pure,Except.pure]
    · intro base savedFP ret s hframe _ hret hpc
      exact stub_returns hframe valid hret (by rw [hpc]; exact hc.suffix)
        (by rw [hpc]; exact linked.marked) _
  | callExhausts lookup _ _ _ short =>
    exact implements_callExhausts (linked.body lookup).1 (linked.frame_fit fit lookup)
      linked.failure (linked.unmarked linked.before) short
  | callBodyExhausts lookup regular arguments arity _ room _ ih =>
    obtain ⟨hf,_,hc⟩ := linked.body lookup
    rw [bodyCode,ite_eq_right regular] at hc
    exact implements_callBodyExhausts hf hc.prefix fit.1 arguments arity room (ordinary_callee hc (ih sep))
  | ret hx => exact lift_plain (Compiler.implements_return hx) rfl

end NormANN.Source.Port
