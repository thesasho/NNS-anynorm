import NormANN.Source.Compiler.PortDerive

namespace NormANN.Source.Port
open WordRam RamLang

/-- Execution parameters shared across a call tree. -/
structure Context (d w : Nat) where
  p : Program
  e : Env d w
  k : Nat
  l : Limits

/-- Exact output state, with upper bounds on time and additional stack, and an exact count of
    requests. An existential log keeps long loops and helper proofs small. -/
def Run (c : Context d w) (free : Nat) (s : Stmt) (l : Locals w) (m : DataMemory w)
    (flow : Flow w) (t : DataMemory w) (time peak : Nat) (calls : Nat := 0) : Prop :=
  ∃ xs i j, Eval c.p c.e free s l m flow t xs i j ∧ Safe c.e c.k c.l xs ∧
    i ≤ time ∧ j ≤ peak ∧ (requests xs).length = calls

def slots (f : RamLang.Function) (args : List (Word w)) : Locals w :=
  args.map some ++ List.replicate f.locals.length none

abbrev Returns (c : Context d w) (free : Nat) (f : RamLang.Function) (args : List (Word w))
    (m : DataMemory w) (v : Word w) (t : DataMemory w) (time peak : Nat) (calls : Nat := 0) :=
  Run c free f.body (slots f args) m (.returned v) t time peak calls

def Readable (c : Context d w) (a : Word w) := a.toNat < c.l.words ∧ ¬ c.e.stack.Contains a
def Writable (c : Context d w) (a : Word w) := Readable c a ∧ c.k ≤ a.toNat

namespace Run
variable {c : Context d w} {free i j n r h q id dst : Nat} {l u : Locals w}
    {m t z : DataMemory w} {a b : Stmt} {flow : Flow w} {x y v : Word w}

theorem contract (run : Run c free a l m flow t i j n) :
    Contract c.p c.e free a l m
      (fun g out xs => g = flow ∧ out = t ∧ Safe c.e c.k c.l xs ∧ (requests xs).length = n) i j := by
  obtain ⟨_,_,_,ev,safe,time,peak,count⟩ := run
  exact Contract.ofEval ev ⟨rfl,rfl,safe,count⟩ time peak

theorem weaken (run : Run c free a l m flow t i j n) (ht : i ≤ r) (hp : j ≤ h) (hc : n = q) :
    Run c free a l m flow t r h q := by
  obtain ⟨_,_,_,ev,safe,time,peak,count⟩ := run
  exact ⟨_,_,_,ev,safe,time.trans ht,peak.trans hp,count.trans hc⟩

theorem pure (ev : Eval c.p c.e free a l m flow t [] i j) : Run c free a l m flow t i j :=
  ⟨_,_,_,ev,by simp [Safe,accesses,Compiler.Separated],le_rfl,le_rfl,rfl⟩

theorem seq (first : Run c free a l m (.next u) t i j n) (second : Run c free b u t flow z r h q) :
    Run c free (.seq a b) l m flow z (i+r) (max j h) (n+q) := by
  obtain ⟨_,_,_,ev,safe,time,peak,count⟩ := first
  obtain ⟨_,_,_,ev',safe',time',peak',count'⟩ := second
  exact ⟨_,_,_,.sequence ev ev',(safe_append ..).mpr ⟨safe,safe'⟩,by omega,by omega,
    by rw [requests_append,List.length_append]; omega⟩

theorem stop (first : Run c free a l m flow t i j n) (hs : flow.stops) :
    Run c free (.seq a b) l m flow t i j n := by
  obtain ⟨_,_,_,ev,safe,time,peak,count⟩ := first
  exact ⟨_,_,_,.sequenceStop ev hs,safe,time,peak,count⟩

theorem branchTrue {test : Condition} (ok : test.eval l = .ok true)
    (yes : Run c free a l m flow t i j n) :
    Run c free (.ite test a b) l m flow t (Compiler.conditionCost test+1+i) j n := by
  obtain ⟨_,_,_,ev,safe,time,peak,count⟩ := yes
  exact ⟨_,_,_,.ifTrue ok ev,safe,by omega,peak,count⟩

theorem branchFalse {test : Condition} (ok : test.eval l = .ok false)
    (no : Run c free b l m flow t i j n) :
    Run c free (.ite test a b) l m flow t (Compiler.conditionCost test+2+i) j n := by
  obtain ⟨_,_,_,ev,safe,time,peak,count⟩ := no
  exact ⟨_,_,_,.ifFalse ok ev,safe,by split <;> omega,peak,count⟩

theorem more {test : Condition} (ok : test.eval l = .ok true)
    (body : Run c free a l m (.next u) t i j n)
    (tail : Run c free (.while test a) u t flow z r h q) :
    Run c free (.while test a) l m flow z (Compiler.conditionCost test+2+i+r) (max j h) (n+q) := by
  obtain ⟨_,_,_,ev,safe,time,peak,count⟩ := body
  obtain ⟨_,_,_,ev',safe',time',peak',count'⟩ := tail
  exact ⟨_,_,_,.whileContinue ok ev ev',(safe_append ..).mpr ⟨safe,safe'⟩,by omega,by omega,
    by rw [requests_append,List.length_append]; omega⟩

theorem call {args : List Atom} {values : List (Word w)} {f : RamLang.Function}
    (lookup : c.p.table.functions[id]? = some f) (reg : id ≠ c.p.id)
    (arguments : args.mapM (Atom.eval l) = .ok values)
    (arity : values.length = f.parameters.length) (room : f.frameSize ≤ free)
    (body : Returns c (free-f.frameSize) f values m v t i j n)
    (assign : writeLocal l dst v = .ok u) :
    Run c free (.call dst id args) l m (.next u) t
      ((Compiler.arguments 0 args).length+10+i) (f.frameSize+j) n := by
  obtain ⟨_,_,_,ev,safe,time,peak,count⟩ := body
  exact ⟨_,_,_,.call lookup reg arguments arity room ev assign,safe,by omega,by omega,count⟩

theorem read {addr : Atom} (ha : addr.eval l = .ok x) (hx : Readable c x)
    (hv : m x = v) (hu : writeLocal l dst v = .ok u) :
    Run c free (.primitive (.load dst addr)) l m (.next u) m
      (Compiler.primitive (.load dst addr)).length 0 := by
  refine ⟨_,_,_,Eval.read ha hv hu,?_,le_rfl,le_rfl,rfl⟩
  obtain ⟨hi,sep⟩ := hx
  simp [Safe,accesses,Compiler.Separated,ABI.applicationEvent,Permitted,hi]
  unfold Region.Contains at sep
  omega

theorem write {addr val : Atom} (ha : addr.eval l = .ok x) (hx : Writable c x)
    (hy : val.eval l = .ok y) (hv : y = v) :
    Run c free (.primitive (.store addr val)) l m (.next l) (update m x v)
      (Compiler.primitive (.store addr val)).length 0 := by
  refine ⟨_,_,_,Eval.storeValue ha hy hv,?_,le_rfl,le_rfl,rfl⟩
  obtain ⟨⟨hi,sep⟩,lo⟩ := hx
  simp [Safe,accesses,Compiler.Separated,ABI.applicationEvent,Permitted,hi,lo]
  unfold Region.Contains at sep
  omega

end Run
end NormANN.Source.Port
