import NormANN.Source.Compiler.PortContract

namespace NormANN.Source.Port.Contract
open WordRam RamLang RamLang.Compiler
variable {p : Program} {e : Env d w} {free work peak : Nat} {tail : Stmt}
    {l u : Locals w} {m r : DataMemory w} {post : Post d w}

/-- Compose a known primitive with a continuation without spelling out the
    intermediate locals or the observable prefix at each use. -/
theorem afterPrimitive {op : Primitive} {event : Option (Access w)}
    (step : op.eval e.ρ l m = .ok (u,r,event))
    (rest : Contract p e free tail u r
      (fun f t ys => post f t (ordinary d event.toList ++ ys)) work peak) :
    Contract p e free (.seq (.primitive op) tail) l m post
      ((Compiler.primitive op).length+work) peak := by
  obtain ⟨_,_,_,_,_,run,hp,ht,hs⟩ := rest
  exact ofEval (.sequence (.primitive step) run) hp (by omega) (by omega)

theorem afterNorm {a : Atom} {dst : Nat} {ptr : Word w}
    (arg : a.eval l = .ok ptr) (room : normDecl.frameSize ≤ free)
    (valid : Valid e m ptr) (assign : writeLocal l dst (reply e m ptr) = .ok u)
    (rest : Contract p e free tail u m
      (fun f t ys => post f t (.norm (request e m ptr) :: ys)) work peak) :
    Contract p e free (.seq (.call dst p.id [a]) tail) l m post
      ((arguments 0 [a]).length+10+normBodyWork+work) (max normDecl.frameSize peak) := by
  obtain ⟨_,_,_,_,_,run,hp,ht,hs⟩ := rest
  exact ofEval (.sequence (.norm arg room valid assign) run) hp (by omega) (by omega)

/-- The continuation sees the return and effects of the callee contract.
    No reduction through its implementation is needed. -/
theorem afterCall {callee dst i j : Nat} {f : RamLang.Function} {as : List Atom}
    {values : List (Word w)} {Q : Post d w}
    (lookup : p.table.functions[callee]? = some f) (regular : callee ≠ p.id)
    (args : as.mapM (Atom.eval l) = .ok values)
    (arity : values.length = f.parameters.length) (room : f.frameSize ≤ free)
    (body : Contract p e (free-f.frameSize) f.body
      (values.map some ++ List.replicate f.locals.length none) m Q i j)
    (finish : ∀ flow t xs, Q flow t xs →
      ∃ v u, flow = .returned v ∧ writeLocal l dst v = .ok u ∧
        Contract p e free tail u t (fun g z ys => post g z (xs++ys)) work peak) :
    Contract p e free (.seq (.call dst callee as) tail) l m post
      ((arguments 0 as).length+10+i+work) (max (f.frameSize+j) peak) := by
  obtain ⟨_,_,_,_,_,run,hp,ht,hs⟩ := body
  obtain ⟨_,_,rfl,assign,rest⟩ := finish _ _ _ hp
  obtain ⟨_,_,_,_,_,run',hp',ht',hs'⟩ := rest
  exact ofEval (.sequence (.call lookup regular args arity room run assign) run')
    hp' (by omega) (by omega)

/-- Automate the lookup, argument and arity checks at a concrete call site.
    The application supplies its stack bound and checked helper contract. -/
macro "port_call " index:num calleeName:term " with " values:term " using " body:term
    " then_budget " work:num peak:num : tactic =>
  `(tactic| refine afterCall (work := $work) (peak := $peak) (callee := $index)
      (f := $calleeName) (values := $values) rfl (by decide) (by rfl) (by rfl)
      (by first | assumption | decide) $body ?_)

end NormANN.Source.Port.Contract
