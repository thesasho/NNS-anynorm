import NormANN.Source.Compiler.PortSimulation

namespace NormANN.Source.Port
open WordRam RamLang RamLang.Compiler RamLang.ABI

structure Start (e : Env d w) (s : Machine w) : Prop where
  pc : s.pc = 0
  sp : s.regs ABI.sp = word w e.stack.base
  limit : s.regs ABI.limit = word w (e.stack.base+e.stack.size)
  fits : e.stack.Fits w

def exit (e : Env d w) (t : Machine w) : Flow w → Prop
  | .returned v => t.regs status = word w 1 ∧ t.regs result = v ∧ t.regs sp = word w e.stack.base
  | .exhausted => t.regs status = word w 2
  | .next _ => False

def params (s : Machine w) (f : RamLang.Function) :=
  (entryValues s f.parameters.length).map some ++ List.replicate f.locals.length none

variable {p : Program} {e : Env d w} {s : Machine w} {f : RamLang.Function}
    {n peak : Nat} {m : DataMemory w} {xs : Log d w} {flow : Flow w}

theorem transfer (fit : p.Fits w) (entry : p.table.functions[p.table.entry]? = some f)
    (regular : p.table.entry ≠ p.id) (start : Start e s) (space : f.frameSize ≤ e.stack.size)
    (run : Eval p e (e.stack.size-f.frameSize) f.body (params s f) s.mem flow m xs n peak)
    (stop : flow.stops) (sep : Separated e.stack (accesses xs)) :
    ∃ t trace, Path p.compile e (e.stack.base+f.frameSize+peak) true
      (10+2*f.parameters.length+n+(if halted flow then 0 else 2)) s t trace xs ∧
      exit e t flow ∧ ApplicationMemory e.stack m t.mem := by
  obtain ⟨_,_,hc⟩ := p.linked.body entry
  rw [bodyCode,if_neg regular] at hc
  obtain ⟨setup,success⟩ := wrapper_parts (Program.wrapper_at entry)
  have hs : CodeAt p.compile.code s.pc
      (parameterCode f.frameSize f.parameters.length ++
        installCode f.frameSize (p.entries p.startPC p.table.entry)) := by
    rw [start.pc]; exact setup
  obtain ⟨t,tr,steps,hpc,frame,proj,bound⟩ :=
    entry_setup (rho := e.ρ) hs hc.prefix start.pc start.sp start.limit start.fits space
  have slots : (params s f).length = f.slots := by simp [params,entryValues,RamLang.Function.slots]
  obtain ⟨u,tr',hu⟩ := simulation p.linked fit run sep e.stack.base (word w 0)
    (8+2*f.parameters.length) t frame
    (by rw [slots]; unfold RamLang.Function.frameSize; omega)
    (success.address_fits fit.1) (by rw [hpc]; exact hc.suffix)
  let top := e.stack.base+f.frameSize+peak
  have init := Path.silent (p := p.compile) (e := e) (top := top) steps
    (bound.mono (by unfold top; omega)) proj
  have body := init.trans (hu.execution.mono (by
    rw [slots]; unfold top RamLang.Function.frameSize; omega))
  cases flow with
  | next _ => contradiction
  | exhausted => exact ⟨_,_,body,hu.post.1,hu.post.2⟩
  | returned v =>
    obtain ⟨pc,_,sp',res,_,app⟩ := hu.post
    have endCode : CodeAt p.compile.code u.pc successCode := by rw [pc]; exact success
    have unmarked : isPort p.compile (u.put status (word w 1)).pc = false := by
      apply p.linked.unmarked
      have ar : p.arity = f.parameters.length := by simp [Program.arity,entry]
      simp only [State.put,pc,Program.startPC,wrapperSize,ar]
      omega
    have endPath := Path.terminal (e := e) (success_terminates endCode)
      (success_stackBound endCode body.finish) unmarked
    refine ⟨u.put status (word w 1),tr++tr',?_,⟨rfl,res,sp'⟩,app⟩
    simpa only [List.nil_append,List.append_nil,halted,Bool.false_eq_true,if_false] using body.trans endPath

/-- Empty capacity at the wrapper fails without touching memory. -/
theorem entry_exhausts (fit : p.Fits w) (entry : p.table.functions[p.table.entry]? = some f)
    (start : Start e s) (short : e.stack.size < f.frameSize) :
    ∃ t, Path p.compile e e.stack.base true 6 s t [] [] ∧ t.regs status = word w 2 ∧ t.mem = s.mem := by
  obtain ⟨hpc,hsp,hlimit,hstack⟩ := start
  obtain ⟨hsetup,_⟩ := wrapper_parts (Program.wrapper_at entry)
  have hinit : CodeAt p.compile.code s.pc initialCode := by rw [hpc]; exact hsetup.prefix.prefix.prefix.prefix
  let t := afterInitial s
  have hs := initial_steps (rho := e.ρ) hinit
  have htpc : t.pc = 2 := by simp [t,afterInitial,State.put,hpc]
  have htsp : t.regs sp = word w e.stack.base := by
    simpa [t,afterInitial,State.put,update,Fin.ext_iff,status,fp,sp] using hsp
  have htlimit : t.regs limit = word w (e.stack.base+e.stack.size) := by
    simpa [t,afterInitial,State.put,update,Fin.ext_iff,status,fp,limit] using hlimit
  have hguard : CodeAt p.compile.code t.pc (guardCode f.frameSize (exhaustionPC f.parameters.length)) := by
    rw [htpc]
    exact hsetup.prefix.prefix.prefix.suffix
  have eq : p.failPC = exhaustionPC f.parameters.length := by
    simp [Program.failPC,Program.arity,entry]
  have herror := p.linked.failure
  rw [eq] at herror
  have hframefit := p.linked.frame_fit fit entry
  have ht := guard_exhausted (rho := e.ρ) hguard herror htsp htlimit (by omega) hstack hframefit
    (by simpa using short)
  refine ⟨_,Path.terminal (hs.then_terminates ht) ?_ ?_,by simp [State.put],rfl⟩
  · have hb : e.stack.base < modulus w := by unfold Region.Fits at hstack; omega
    have hsbound : (s.regs sp).toNat ≤ e.stack.base := by rw [hsp,word_toNat_of_lt hb]
    have htbound : (t.regs sp).toNat ≤ e.stack.base := by rw [htsp,word_toNat_of_lt hb]
    exact StackBound.trans hs (quiet_stackBound hinit
      (by simp [Quiet,initialCode,straightInstruction,Instr.destination,Fin.ext_iff,status,fp,sp]) hsbound)
      (exhausted_stackBound hguard herror htsp htlimit (by omega) hstack hframefit
        (by simpa using short) htbound)
  · have hpc' := guard_decision htsp htlimit (by omega) hstack hframefit (exhausted := p.failPC)
    rw [if_pos (by omega),eq] at hpc'
    simpa only [State.put,hpc',eq] using p.linked.unmarked p.linked.before

/-- Source contract transfer charges every instruction including the final
    unmarked halt. The caller may inspect the ordered trace and exact charges. -/
theorem Contract.compiled {post : Post d w} {l : Limits} {k : Nat}
    (h : Contract p e (e.stack.size-f.frameSize) f.body (params s f) s.mem post n peak)
    (fit : p.Fits w) (entry : p.table.functions[p.table.entry]? = some f)
    (regular : p.table.entry ≠ p.id) (start : Start e s) (space : f.frameSize ≤ e.stack.size)
    (hw : e.words = l.words) (lo : k ≤ e.stack.base) (hi : e.stack.base+e.stack.size ≤ e.words)
    (time : 12+2*f.parameters.length+n ≤ l.steps)
    (ok : ∀ flow m xs, post flow m xs →
      flow.stops ∧ Safe e k l xs ∧ ((requests xs).length ≤ l.calls ∨ l.steps ≤ l.calls)) :
    ∃ t flow m xs trace steps, post flow m xs ∧ exit e t flow ∧ ApplicationMemory e.stack m t.mem ∧
      Path p.compile e (e.stack.base+f.frameSize+peak) true steps s t trace xs ∧
      Exec p.compile e.oracle e.ρ e.bits k l s t steps (requests xs).length ∧
      steps ≤ l.steps ∧ Runs p.compile e.oracle e.ρ e.bits k l s t := by
  obtain ⟨flow,m,xs,i,j,run,hp,ht,hs⟩ := h
  obtain ⟨stop,⟨sep,safe⟩,calls⟩ := ok _ _ _ hp
  obtain ⟨t,trace,path,out,app⟩ := transfer fit entry regular start space run stop sep
  have exec := path.exec hw lo hi safe
  have steps : 10+2*f.parameters.length+i+(if halted flow then 0 else 2) ≤ l.steps := by
    split <;> omega
  exact ⟨t,flow,m,xs,trace,_,hp,out,app,path.mono (by omega),exec,steps,
    _,_,exec,steps,calls.elim id (fun h => path.calls.trans (steps.trans h))⟩

end NormANN.Source.Port
