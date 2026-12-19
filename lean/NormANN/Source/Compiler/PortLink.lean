import NormANN.Source.Compiler.PortEval

namespace NormANN.Source.Port
open WordRam RamLang RamLang.Compiler RamLang.ABI

abbrev savedSP : Reg registers := 10

def exchange : Code :=
  [.mov savedSP (.reg sp), .add address (.reg fp) (.imm 2), .load sp (.reg address),
   .halt, .mov result (.reg sp), .mov sp (.reg savedSP)]

def stub := exchange ++ epilogue

theorem stub_cost : stub.length = normBodyWork := rfl

def extent (port id : Nat) (f : RamLang.Function) :=
  prologue.length + if id = port then stub.length else size f.body

def ranges (port id pc : Nat) : List RamLang.Function → List FunctionLayout
  | [] => []
  | f :: fs => ⟨pc,extent port id f,f.frameSize⟩ ::
      ranges port (id+1) (pc+extent port id f) fs

def bodyCode (port id : Nat) (frames entries : FunctionId → Nat) (fail pc : Nat)
    (f : RamLang.Function) : Code :=
  prologue ++ if id = port then stub else lower frames entries fail (pc+2) f.body

def emit (port : Nat) (frames entries : FunctionId → Nat) (fail id pc : Nat) :
    List RamLang.Function → Code
  | [] => []
  | f :: fs => bodyCode port id frames entries fail pc f ++
      emit port frames entries fail (id+1) (pc+extent port id f) fs

theorem ranges_body {code : WordRam.Program registers} {i : Nat} {f : RamLang.Function}
    (port id pc : Nat) (fs : List RamLang.Function)
    (frames entries : FunctionId → Nat) (fail : Nat)
    (hc : CodeAt code pc (emit port frames entries fail id pc fs)) (hi : fs[i]? = some f) :
    ∃ l, (ranges port id pc fs)[i]? = some l ∧ pc ≤ l.entry ∧ l.frameWords = f.frameSize ∧
      l.extent = extent port (id+i) f ∧
      CodeAt code l.entry (bodyCode port (id+i) frames entries fail l.entry f) := by
  induction fs generalizing id pc i with
  | nil => simp at hi
  | cons first rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hi
      subst f
      exact ⟨⟨pc,extent port id first,first.frameSize⟩,rfl,le_rfl,rfl,rfl,hc.prefix⟩
    | succ i =>
      have len : (bodyCode port id frames entries fail pc first).length = extent port id first := by
        unfold bodyCode extent
        split <;> simp [lower_length]
      have tail := hc.suffix
      rw [len] at tail
      obtain ⟨l,hl,hp,hf,he,hb⟩ := ih _ _ tail hi
      rw [show id+1+i = id+(i+1) by omega] at he hb
      exact ⟨l,hl,by omega,hf,he,hb⟩

namespace Program
variable (p : Program)

def arity := (p.table.functions[p.table.entry]?.map (·.parameters.length)).getD 0
def frames (id : FunctionId) := (p.table.functions[id]?.map RamLang.Function.frameSize).getD 0
def layout (pc : Nat) := ranges p.id 0 pc p.table.functions.toList
def entries (pc id : Nat) := ((p.layout pc)[id]?.map FunctionLayout.entry).getD 0
def code (pc fail : Nat) :=
  emit p.id p.frames (p.entries pc) fail 0 pc p.table.functions.toList
def mark (pc : Nat) := p.entries pc p.id + 2 + 3

/-- The start of the table can follow a custom public entry adapter. -/
def linkAt (pre : Code) (pc fail : Nat) : NormANN.Program :=
  ⟨(pre ++ p.code pc fail).toArray,[p.mark pc]⟩

def startPC := wrapperSize p.arity
def failPC := exhaustionPC p.arity
def header := wrapper (p.frames p.table.entry) (p.entries p.startPC p.table.entry) p.arity
def compile := p.linkAt p.header p.startPC p.failPC

theorem header_size : p.header.length = p.startPC := wrapper_length ..

def FitsAt (pc : Nat) (image : NormANN.Program) (w : Nat) :=
  image.code.size < modulus w ∧ ∀ l ∈ p.layout pc, l.frameWords < modulus w

def Fits (w : Nat) := p.FitsAt p.startPC p.compile w

end Program

variable {p : Program} {pc fail id w : Nat} {image : NormANN.Program} {f : RamLang.Function}

/-- Enough information for the simulation, independent of the entry adapter. -/
structure Linked (p : Program) (pc fail : Nat) (image : NormANN.Program) : Prop where
  atBody : CodeAt image.code pc (p.code pc fail)
  ports : image.ports = [p.mark pc]
  failure : CodeAt image.code fail errorCode
  before : fail+1 < pc

theorem Linked.lookup (h : Linked p pc fail image) (hi : p.table.functions[id]? = some f) :
    ∃ l, (p.layout pc)[id]? = some l ∧ pc ≤ l.entry ∧ l.frameWords = f.frameSize ∧
      l.extent = extent p.id id f ∧
      CodeAt image.code l.entry (bodyCode p.id id p.frames (p.entries pc) fail l.entry f) := by
  simpa only [Program.layout,Nat.zero_add] using ranges_body p.id 0 pc p.table.functions.toList
    p.frames (p.entries pc) fail h.atBody (i := id) (f := f) (by simpa using hi)

theorem Linked.body (h : Linked p pc fail image) (hi : p.table.functions[id]? = some f) :
    p.frames id = f.frameSize ∧ pc ≤ p.entries pc id ∧
    CodeAt image.code (p.entries pc id)
      (bodyCode p.id id p.frames (p.entries pc) fail (p.entries pc id) f) := by
  obtain ⟨l,hl,hp,_,_,hc⟩ := h.lookup hi
  have he : p.entries pc id = l.entry := by simp [Program.entries,hl]
  rw [he]
  exact ⟨by simp [Program.frames,hi],hp,hc⟩

theorem Linked.frame_fit (h : Linked p pc fail image) (fit : p.FitsAt pc image w)
    (hi : p.table.functions[id]? = some f) : f.frameSize < modulus w := by
  obtain ⟨l,hl,_,hf,_⟩ := h.lookup hi
  rw [← hf]
  exact fit.2 l (List.mem_of_getElem? hl)

theorem Linked.unmarked (h : Linked p pc fail image) (hi : id < pc) : isPort image id = false := by
  have hb := (h.body p.external).2.1
  have hn : id ≠ p.mark pc := by unfold Program.mark; omega
  simp [isPort,h.ports,hn]

theorem Linked.marked (h : Linked p pc fail image) : isPort image (p.mark pc) := by
  have hb := (h.body p.external).2.2
  simp only [bodyCode,if_true] at hb
  have ht : image.code[p.mark pc]? = some .halt := hb.suffix 3 _ rfl
  simp [isPort,h.ports,ht]

theorem Program.linked (p : Program) : Linked p p.startPC p.failPC p.compile := by
  have h := CodeAt.toArray (p.header ++ p.code p.startPC p.failPC)
  refine ⟨?_,rfl,?_,?_⟩
  · simpa only [p.header_size,Nat.zero_add] using h.suffix
  · have eq : p.header =
        (parameterCode (p.frames p.table.entry) p.arity ++
          installCode (p.frames p.table.entry) (p.entries p.startPC p.table.entry) ++ successCode)
        ++ errorCode := by
      simp [header,wrapper,parameterCode,initialCode,guardCode,installCode,successCode,errorCode,
        List.append_assoc]
    have hw : CodeAt p.compile.code 0 p.header := h.prefix
    rw [eq] at hw
    simpa only [parameterCode,initialCode,guardCode,installCode,successCode,List.length_append,
      List.length_cons,List.length_nil,entryArguments_length,failPC,exhaustionPC,Nat.zero_add,
      ←Nat.add_assoc,Nat.reduceAdd,show 5+2*p.arity+3+2 = 10+2*p.arity by omega] using hw.suffix
  · unfold startPC failPC wrapperSize exhaustionPC
    omega

theorem Program.wrapper_at (hi : p.table.functions[p.table.entry]? = some f) :
    CodeAt p.compile.code 0
      (wrapper f.frameSize (p.entries p.startPC p.table.entry) f.parameters.length) := by
  have h : CodeAt p.compile.code 0 p.header :=
    (CodeAt.toArray (p.header ++ p.code p.startPC p.failPC)).prefix
  have ha : p.arity = f.parameters.length := by simp [Program.arity,hi]
  unfold Program.header at h
  rw [(p.linked.body hi).1,ha] at h
  exact h

end NormANN.Source.Port
