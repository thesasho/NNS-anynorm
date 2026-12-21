import NormANN.Source.Compiler.Request
import RamLang.Primitive

/-! Capacity-aware source rules with a single separately declared external function. -/
namespace NormANN.Source.Port
open WordRam RamLang RamLang.Compiler

/-- Save sp, load the pointer (address and load), request, copy the result,
    restore sp and execute the usual six-instruction return. The enclosing
    call pays for the guard, argument, prologue and result spill. -/
def normBodyWork := 6 + epilogue.length

/-- Work is measured in target instructions. Peak counts additional live
    stack words beyond the current invocation. Oracle requests are in the log. -/
inductive Eval (p : Program) (e : Env d w) :
    Nat → Stmt → Locals w → DataMemory w → Flow w → DataMemory w → Log d w → Nat → Nat → Prop
  | skip : Eval p e free .skip l m (.next l) m [] 0 0
  | primitive (h : op.eval e.ρ l m = .ok (l',m',event)) :
      Eval p e free (.primitive op) l m (.next l') m' (ordinary d event.toList)
        (Compiler.primitive op).length 0
  | sequence (first : Eval p e free a l m (.next u) r xs i j)
      (second : Eval p e free b u r flow t ys k q) :
      Eval p e free (.seq a b) l m flow t (xs++ys) (i+k) (max j q)
  | sequenceStop (first : Eval p e free a l m flow t xs i j) (stop : flow.stops) :
      Eval p e free (.seq a b) l m flow t xs i j
  | ifTrue (test : c.eval l = .ok true) (yes : Eval p e free a l m flow t xs i j) :
      Eval p e free (.ite c a b) l m flow t xs (conditionCost c+1+i) j
  | ifFalse (test : c.eval l = .ok false) (no : Eval p e free b l m flow t xs i j) :
      Eval p e free (.ite c a b) l m flow t xs
        (conditionCost c+1+i+(if flow.continues then 1 else 0)) j
  | whileFalse (test : c.eval l = .ok false) :
      Eval p e free (.while c a) l m (.next l) m [] (conditionCost c+2) 0
  | whileContinue (test : c.eval l = .ok true)
      (body : Eval p e free a l m (.next u) r xs i j)
      (tail : Eval p e free (.while c a) u r flow t ys k q) :
      Eval p e free (.while c a) l m flow t (xs++ys) (conditionCost c+2+i+k) (max j q)
  | whileStop (test : c.eval l = .ok true)
      (body : Eval p e free a l m flow t xs i j) (stop : flow.stops) :
      Eval p e free (.while c a) l m flow t xs (conditionCost c+1+i) j
  | call (lookup : p.table.functions[callee]? = some f) (regular : callee ≠ p.id)
      (arguments : as.mapM (Atom.eval l) = .ok values)
      (arity : values.length = f.parameters.length) (room : f.frameSize ≤ free)
      (body : Eval p e (free-f.frameSize) f.body
        (values.map some ++ List.replicate f.locals.length none) m (.returned v) t xs i j)
      (assign : writeLocal l dst v = .ok u) :
      Eval p e free (.call dst callee as) l m (.next u) t xs
        ((Compiler.arguments 0 as).length+10+i) (f.frameSize+j)
  | norm (argument : a.eval l = .ok ptr) (room : normDecl.frameSize ≤ free)
      (valid : Valid e m ptr) (assign : writeLocal l dst (reply e m ptr) = .ok u) :
      Eval p e free (.call dst p.id [a]) l m (.next u) m [.norm (request e m ptr)]
        ((Compiler.arguments 0 [a]).length+10+normBodyWork) normDecl.frameSize
  | callExhausts (lookup : p.table.functions[callee]? = some f)
      (arguments : as.mapM (Atom.eval l) = .ok values)
      (arity : values.length = f.parameters.length) (destination : dst < l.length)
      (short : free < f.frameSize) :
      Eval p e free (.call dst callee as) l m .exhausted m [] 4 0
  | callBodyExhausts (lookup : p.table.functions[callee]? = some f) (regular : callee ≠ p.id)
      (arguments : as.mapM (Atom.eval l) = .ok values)
      (arity : values.length = f.parameters.length) (destination : dst < l.length)
      (room : f.frameSize ≤ free)
      (body : Eval p e (free-f.frameSize) f.body
        (values.map some ++ List.replicate f.locals.length none) m .exhausted t xs i j) :
      Eval p e free (.call dst callee as) l m .exhausted t xs
        ((Compiler.arguments 0 as).length+8+i) (f.frameSize+j)
  | ret (value : a.eval l = .ok v) :
      Eval p e free (.ret a) l m (.returned v) m [] ((atom ABI.result a).length+epilogue.length) 0

variable {p : Program} {e : Env d w} {free i j : Nat} {s : Stmt} {l : Locals w}
    {m t : DataMemory w} {flow : Flow w} {xs : Log d w}

theorem Eval.length (h : Eval p e free s l m flow t xs i j) :
    match flow with
    | .next u => u.length = l.length
    | _ => True := by
  induction h with
  | skip | whileFalse => rfl
  | primitive h => exact Primitive.length h
  | sequence _ _ ha hb | whileContinue _ _ _ ha hb =>
    cases ‹Flow _› with
    | next _ => exact hb.trans ha
    | _ => trivial
  | ifTrue _ _ ih | ifFalse _ _ ih | sequenceStop _ _ ih | whileStop _ _ _ ih => cases ‹Flow _› <;> exact ih
  | call _ _ _ _ _ _ assign _ | norm _ _ _ assign => exact writeLocal_preserves_length assign
  | callExhausts | callBodyExhausts | ret => trivial

end NormANN.Source.Port
