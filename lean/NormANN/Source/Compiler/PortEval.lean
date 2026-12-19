import NormANN.Source.Compiler.Request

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

/-- Every ordinary derivation transfers unchanged. The external signature
    has a skip body, so plain evaluation can never return a fake reply. -/
theorem Eval.ofPlain {log : List (Access w)}
    (h : Evaluation p.table e.ρ free s l m flow t log) :
    Eval p e free s l m flow t (ordinary d log) (instructions h) (extraStack h) := by
  induction h with
  | skip => exact .skip
  | primitive h => exact .primitive h
  | sequence _ _ a b =>
    rw [ordinary,List.map_append]
    exact .sequence a b
  | sequenceStop _ stop a => exact .sequenceStop a stop
  | ifTrue test _ a => exact .ifTrue test a
  | ifFalse test _ a => exact .ifFalse test a
  | whileFalse test => exact .whileFalse test
  | whileContinue test _ _ a b =>
    rw [ordinary,List.map_append]
    exact .whileContinue test a b
  | whileStop test _ stop a => exact .whileStop test a stop
  | call lookup args arity room body assign ih =>
    refine .call lookup ?_ args arity room ih assign
    intro eq
    rw [eq,p.external] at lookup
    cases lookup
    cases body
  | callExhausts lookup args arity dest short => exact .callExhausts lookup args arity dest short
  | callBodyExhausts lookup args arity dest room body ih =>
    refine .callBodyExhausts lookup ?_ args arity dest room ih
    intro eq
    rw [eq,p.external] at lookup
    cases lookup
    cases body
  | ret h => exact .ret h

/-- An execution with no requests can be replayed by ordinary RamLang
    with the same observable accesses, work and simultaneous stack use. -/
theorem Eval.toPlain (h : Eval p e free s l m flow t xs i j) (none : requests xs = []) :
    ∃ h' : Evaluation p.table e.ρ free s l m flow t (accesses xs),
      instructions h' = i ∧ extraStack h' = j := by
  induction h with
  | skip => exact ⟨.skip,rfl,rfl⟩
  | primitive h =>
    rw [accesses_ordinary]
    exact ⟨.primitive h,rfl,rfl⟩
  | sequence _ _ ih₁ ih₂ =>
    rw [requests_append,List.append_eq_nil_iff] at none
    obtain ⟨a,rfl,rfl⟩ := ih₁ none.1
    obtain ⟨b,rfl,rfl⟩ := ih₂ none.2
    rw [accesses_append]
    exact ⟨.sequence a b,rfl,rfl⟩
  | sequenceStop _ stop ih =>
    obtain ⟨a,rfl,rfl⟩ := ih none
    exact ⟨.sequenceStop a stop,rfl,rfl⟩
  | ifTrue test _ ih =>
    obtain ⟨a,rfl,rfl⟩ := ih none
    exact ⟨.ifTrue test a,rfl,rfl⟩
  | ifFalse test _ ih =>
    obtain ⟨b,rfl,rfl⟩ := ih none
    exact ⟨.ifFalse test b,rfl,rfl⟩
  | whileFalse test => exact ⟨.whileFalse test,rfl,rfl⟩
  | whileContinue test _ _ ih₁ ih₂ =>
    rw [requests_append,List.append_eq_nil_iff] at none
    obtain ⟨a,rfl,rfl⟩ := ih₁ none.1
    obtain ⟨b,rfl,rfl⟩ := ih₂ none.2
    rw [accesses_append]
    exact ⟨.whileContinue test a b,rfl,rfl⟩
  | whileStop test _ stop ih =>
    obtain ⟨a,rfl,rfl⟩ := ih none
    exact ⟨.whileStop test a stop,rfl,rfl⟩
  | call hf _ args arity room _ assign ih =>
    obtain ⟨body,rfl,rfl⟩ := ih none
    exact ⟨.call hf args arity room body assign,rfl,rfl⟩
  | norm => cases none
  | callExhausts hf args arity dest short =>
    exact ⟨.callExhausts hf args arity dest short,rfl,rfl⟩
  | callBodyExhausts hf _ args arity dest room _ ih =>
    obtain ⟨body,rfl,rfl⟩ := ih none
    exact ⟨.callBodyExhausts hf args arity dest room body,rfl,rfl⟩
  | ret h => exact ⟨.ret h,rfl,rfl⟩

open Stack in
theorem Eval.sufficient {table : Array Nat} (ok : Stack.analyze p.table = .ok table)
    (run : Eval p e free s l m flow t xs i j) (h : need (words table) s ≤ free) :
    flow ≠ .exhausted ∧ j ≤ need (words table) s := by
  induction run with
  | skip | primitive | ret | whileFalse => simp
  | sequence _ _ ia ib | whileContinue _ _ _ ia ib =>
    simp only [need] at *
    constructor
    · exact (ib (by omega)).1
    · have := (ia (by omega)).2
      have := (ib (by omega)).2
      omega
  | sequenceStop _ _ ih | ifTrue _ _ ih | ifFalse _ _ ih | whileStop _ _ _ ih =>
    simp only [need] at *
    exact ⟨(ih (by omega)).1,Nat.le_trans (ih (by omega)).2 (by omega)⟩
  | call hf _ _ _ _ _ _ ih =>
    rw [need, equation ok hf] at h
    rw [need, equation ok hf]
    exact ⟨by simp,Nat.add_le_add_left (ih (by omega)).2 _⟩
  | norm =>
    rw [need, equation ok p.external]
    exact ⟨by simp, Nat.le_add_right ..⟩
  | callExhausts hf _ _ _ _ =>
    rw [need,equation ok hf] at h
    omega
  | callBodyExhausts hf _ _ _ _ _ _ ih =>
    rw [need,equation ok hf] at h
    exact ((ih (by omega)).1 rfl).elim

end NormANN.Source.Port
