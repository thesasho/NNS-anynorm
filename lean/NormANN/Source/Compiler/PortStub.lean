import NormANN.Source.Compiler.PortPath

namespace NormANN.Source.Port
open WordRam RamLang RamLang.Compiler RamLang.ABI

def halted : Flow w → Bool
  | .exhausted => true
  | _ => false

structure Fragment (image : NormANN.Program) (e : Env d w)
    (base top : Nat) (savedFP : Word w) (returnPC endPC : Nat)
    (flow : Flow w) (mem : DataMemory w) (observed : Log d w)
    (n : Nat) (s t : Machine w) (trace : List (Access w)) : Prop where
  execution : Path image e top (halted flow) n s t trace observed
  post : TargetPost e.stack base savedFP returnPC endPC flow mem t
  policy : (framePolicy e.stack base top).AllowsTrace trace

variable {image : NormANN.Program} {e : Env d w} {base ret : Nat} {saved ptr : Word w}
    {m : DataMemory w} {s : Machine w}

private theorem exchange_path (hf : FrameState e.stack base [some ptr] saved ret m s)
    (hv : Valid e m ptr) (hc : CodeAt image.code s.pc exchange)
    (mark : isPort image (s.pc+3)) :
    ∃ t, Path image e (base+3) false 6 s t [.dataRead (slotAddress base 0) ptr]
      [.norm (request e m ptr)] ∧ t.pc = s.pc+6 ∧ t.regs result = reply e m ptr ∧
      FrameState e.stack base [some ptr] saved ret m t := by
  let a := slotAddress (w := w) base 0
  let t₁ := s.put savedSP (s.regs sp)
  let t₂ := t₁.put address a
  let t₃ := t₂.put sp ptr
  let t₄ := t₃.put sp (BitVec.ofInt w (e.oracle (buffer t₃ d)))
  let t₅ := t₄.put result (t₄.regs sp)
  let t₆ := t₅.put sp (s.regs sp)
  have h₁ : WordRam.Step image.code e.ρ s t₁ none := by
    unfold WordRam.Step WordRam.step
    rw [hc.head]
    rfl
  have h₂ : WordRam.Step image.code e.ρ t₁ t₂ none := by
    unfold WordRam.Step WordRam.step
    rw [show t₁.pc = s.pc+1 from rfl,hc.tail.head]
    change StepResult.next (t₁.put address (s.regs fp + word w 2)) none = _
    rw [hf.framePointer,Compiler.word_add]
    rfl
  have h₃ : WordRam.Step image.code e.ρ t₂ t₃ (some (.dataRead a ptr)) := by
    unfold WordRam.Step WordRam.step
    rw [show t₂.pc = s.pc+1+1 from rfl,hc.tail.tail.head]
    change StepResult.next (t₂.put sp (s.mem a)) (some (.dataRead a (s.mem a))) = _
    rw [show s.mem a = ptr from hf.localValues 0 ptr rfl]
  have hp : t₃.regs 0 = ptr := rfl
  have hb := hv.physical hp hf.applicationMemory
  have h₅ : WordRam.Step image.code e.ρ t₄ t₅ none := by
    unfold WordRam.Step WordRam.step
    rw [show t₄.pc = s.pc+4 from rfl,hc 4 _ (by rfl : exchange[4]? = some (.mov result (.reg sp)))]
    rfl
  have h₆ : WordRam.Step image.code e.ρ t₅ t₆ none := by
    unfold WordRam.Step WordRam.step
    rw [show t₅.pc = s.pc+5 from rfl,hc 5 _ (by rfl : exchange[5]? = some (.mov sp (.reg savedSP)))]
    rfl
  have bs : (s.regs sp).toNat ≤ base+3 := hf.sp_le le_rfl
  have done : Path image e (base+3) false 2 t₄ t₆ [] [] :=
    .next h₅ (.inr ⟨bs,rfl,.inl (hc 4 _ rfl)⟩)
      (.next h₆ (.inr ⟨bs,rfl,.inr (hc 5 _ rfl)⟩) (.done bs))
  have port : Path image e (base+3) false 3 t₃ t₆ [] [.norm (request e m ptr)] := by
    have h := Path.norm (s := t₃) mark (hv.portOK hp hf.applicationMemory)
      (show (t₃.regs savedSP).toNat ≤ base+3 from bs) done
    rw [hb] at h
    exact h
  refine ⟨t₆,?_,rfl,?_,⟨hf.stackFits,hf.baseLower,hf.frameUpper,hf.framePointer,hf.stackPointer,
    hf.stackLimit,hf.localValues,hf.savedFrame,hf.savedLink,hf.applicationMemory⟩⟩
  · have h := Path.next h₃ (.inl bs) port
    change Path _ _ _ _ _ _ _ _ (ordinary d (projectTrace e.stack [.dataRead a ptr]) ++ _) at h
    rw [project_stack_read (hf.slotInside (i := 0) (by simp))] at h
    exact .next h₁ (.inl bs) (.next h₂ (.inl bs) h)
  · change BitVec.ofInt w (e.oracle (buffer t₃ d)) = _
    rw [hb]
    rfl

/-- The external body obeys the ordinary return convention and accesses only
    its parameter and two saved header words in the physical stack. -/
theorem stub_returns (hf : FrameState e.stack base [some ptr] saved ret m s)
    (hv : Valid e m ptr) (hr : ret < modulus w)
    (hc : CodeAt image.code s.pc stub) (mark : isPort image (s.pc+3)) (endPC : Nat) :
    ∃ t trace, Fragment image e base (base+3) saved ret endPC
      (.returned (reply e m ptr)) m [.norm (request e m ptr)] normBodyWork s t trace := by
  obtain ⟨t,ht,hpc,hv',h⟩ := exchange_path hf hv hc.prefix mark
  have he : CodeAt image.code t.pc epilogue := by rw [hpc]; exact hc.suffix
  obtain ⟨pc,hfp,hsp,hres,_⟩ := epilogue_restores h.framePointer h.savedLink h.savedFrame hr
  have hl : (afterEpilogue t).regs limit = word w (e.stack.base+e.stack.size) := h.stackLimit
  have hb := h.frameFits
  change base+3 < modulus w at hb
  have hp : projectTrace e.stack (returnTrace t) = [] := by
    simp only [returnTrace,h.framePointer,Compiler.word_add]
    rw [show ∀ (a b : Access w), [a,b] = [a] ++ [b] from fun _ _ => rfl, project_append,
      project_stack_read (h.headerInside (i := 1) (by decide)),
      project_stack_read (by simpa using! h.headerInside (i := 0) (by decide))]
    rfl
  have tail := Path.silent (p := image) (e := e) (top := base+3) (epilogue_steps he)
    (epilogue_stackBound he (h.sp_le le_rfl) (by
      rw [h.framePointer,word_toNat_of_lt (by omega)]
      omega)) hp
  refine ⟨_,_,ht.trans tail,⟨pc,hfp,hsp,hres.trans hv',hl,h.applicationMemory⟩,?_⟩
  simp only [returnTrace,h.framePointer,Compiler.word_add,List.singleton_append]
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl <;> apply Or.inr <;>
    simp only [slotAddress,Nat.add_zero,word_toNat_of_lt (by omega : base+2 < modulus w),
      word_toNat_of_lt (by omega : base+1 < modulus w),word_toNat_of_lt (by omega : base < modulus w)] <;>
    omega

end NormANN.Source.Port
