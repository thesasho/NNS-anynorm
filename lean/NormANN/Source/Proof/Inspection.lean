import NormANN.Source.Correctness
import NormANN.Source.Programs
import NormANN.Source.Compiler.CallSites

namespace NormANN.Source
open WordRam RamLang RamLang.Compiler RamLang.ABI

/-- The final public adapter preserves the stack convention even for
    calls on branches that are never visited by a particular run. -/
theorem linked_sites (p : Port.Program) (build : Bool) (space id : Nat)
    (f : RamLang.Function) (hf : p.table.functions[id]? = some f) (regular : id ≠ p.id) :
    let code := (Adapter.image p build space).code
    CodeAt code (p.entries 3 id) prologue ∧
      Stack.Sites code p.frames (p.entries 3) 1 (p.entries 3 id+2) f.body := by
  have linked : Port.Linked p 3 1 (Adapter.image p build space) := Adapter.linked
  have body := (linked.body hf).2.2
  rw [Port.bodyCode,if_neg regular] at body
  exact ⟨body.prefix,Stack.lower_sites body.suffix⟩

namespace Inspection

structure Image where
  name : String
  bundle : Bundle
  build : Bool
  source : Port.Program
  space : Nat
  image : NormANN.Program

def build : Image := ⟨"Build",buildSource,true,buildTable,buildStack,buildProgram⟩
def query : Image := ⟨"Query",querySource,false,queryTable,queryStack,queryProgram⟩

def containsCode (p : NormANN.Program) (pc : Nat) (code : Code) : Bool :=
  p.code.extract pc (pc+code.length) == code.toArray

/-- Walk syntax independently of execution. A site includes the guard,
    argument stores, frame installation, link and result spill. -/
def sites (p : Port.Program) (m : NormANN.Program) (pc : Nat) : Stmt → Bool
  | .skip | .primitive _ => true
  | .seq a b => sites p m pc a && sites p m (pc+size a) b
  | .ite c a b =>
      let no := pc+conditionCost c+1
      sites p m no b && sites p m (no+size b+1) a
  | .while c a => sites p m (pc+conditionCost c+2) a
  | .call dst id args =>
      id < p.table.functions.size &&
        containsCode m pc (callSetup (p.frames id) (p.entries 3 id) 1 args ++ spill dst result)
  | .ret x => containsCode m pc (atom result x ++ epilogue)

def Image.inspect (spec : Image) : Except String Unit := do
  let p := spec.source
  let m := spec.image
  let fs := p.table.functions
  unless spec.bundle.program (if spec.build then "build" else "query") == p.table &&
      (Port.validate p.table p.id).toOption.isSome && fs[p.id]? == some normDecl do
    throw "missing or invalid function"
  let depths ← Stack.analyze p.table
  unless depths[p.table.entry]? == some spec.space && spec.space ≤ 65536 &&
      (!spec.build || depths[5]? == some 65) do throw "incorrect stack reservation"
  unless m.ports == [p.mark 3] && isPort m (p.mark 3) do throw "incorrect norm port"
  let ranges := p.layout 3
  unless ranges.length == fs.size do throw "missing function range"
  let mut pc := 3
  for h : i in [:fs.size] do
    let f := fs[i]
    let some l := ranges[i]? | throw "missing layout"
    unless l.entry == pc && l.frameWords == f.frameSize && l.extent == Port.extent p.id i f &&
        l.extent > 0 && containsCode m pc prologue do throw s!"invalid range for {f.name}"
    if i == p.id then
      unless containsCode m (pc+2) Port.stub do throw "incorrect norm stub"
    else
      unless sites p m (pc+2) f.body do throw s!"invalid stack call or return in {f.name}"
      unless containsCode m (pc+2) (lower p.frames (p.entries 3) 1 (pc+2) f.body) do
        throw s!"wrong body for {f.name}"
    pc := pc+l.extent
  unless m.code[0]? == some (.jump pc) && containsCode m 1 errorCode &&
      containsCode m pc (Adapter.adapter p spec.build spec.space) do throw "incorrect public adapter"
  if spec.build then
    unless containsCode m (pc+(Adapter.beginCode true).length) (Adapter.invoke p 5 14 65) do
      throw "invalid sizing call"
  let entry := pc+(Adapter.prepare p spec.build).length
  unless containsCode m entry (Adapter.invoke p p.table.entry Adapter.stackOffset spec.space) &&
      containsCode m (entry+13) Adapter.finishCode &&
      m.code.size == entry+13+Adapter.finishCode.length do throw "invalid entry call or halt"
  let success := entry+13+1
  for h : i in [:m.code.size] do
    match m.code[i] with
    | .halt =>
      unless i == 2 || i == success || i == p.mark 3 do throw s!"unexpected halt at {i}"
      unless isPort m i == (i == p.mark 3) do throw s!"wrong port at {i}"
    | .call reg target =>
      unless reg == link && ranges.any (·.entry == target) do throw s!"invalid call at {i}"
    | .jumpReg _ =>
      unless containsCode m (i+1-epilogue.length) epilogue do throw s!"invalid return at {i}"
    | .jump target | .branch _ _ _ target =>
      unless target < m.code.size do throw s!"invalid branch at {i}"
    | _ => pure ()

def Image.check (spec : Image) : IO Unit := do
  IO.ofExcept spec.inspect
  let calls := spec.image.code.countP (fun op => match op with | .call .. => true | _ => false)
  IO.println s!"{spec.name}  {spec.source.table.functions.size} functions  {calls} calls  {spec.space} stack words  {spec.image.code.size} instructions  norm at PC {spec.source.mark 3}"

end Inspection
end NormANN.Source
