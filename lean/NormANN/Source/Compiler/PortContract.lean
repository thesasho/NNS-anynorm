import NormANN.Source.Compiler.PortEval

namespace NormANN.Source.Port
open WordRam RamLang RamLang.Compiler

/-- Ordinary accesses must respect the public limits and avoid stack
    storage. Validity of norm requests is part of Eval itself. -/
def Safe (e : Env d w) (protectedWords : Nat) (limits : Limits) (xs : Log d w) : Prop :=
  Separated e.stack (accesses xs) ∧ ∀ a ∈ accesses xs, Permitted limits protectedWords (some a)

theorem safe_append (e : Env d w) (k : Nat) (limits : Limits) (xs ys : Log d w) :
    Safe e k limits (xs ++ ys) ↔ Safe e k limits xs ∧ Safe e k limits ys := by
  simp only [Safe,Separated,accesses_append,List.forall_mem_append]
  tauto

abbrev Post (d w : Nat) := Flow w → DataMemory w → Log d w → Prop

def Contract (p : Program) (e : Env d w) (free : Nat) (s : Stmt) (l : Locals w)
    (m : DataMemory w) (post : Post d w) (work peak : Nat) : Prop :=
  ∃ flow t xs i j, Eval p e free s l m flow t xs i j ∧ post flow t xs ∧ i ≤ work ∧ j ≤ peak

namespace Contract
variable {p : Program} {e : Env d w} {free work peak : Nat} {s a b : Stmt}
    {l : Locals w} {m : DataMemory w} {post : Post d w}

theorem ofEval {flow : Flow w} {t : DataMemory w} {xs : Log d w} {i j : Nat}
    (run : Eval p e free s l m flow t xs i j) (ok : post flow t xs)
    (time : i ≤ work) (space : j ≤ peak) : Contract p e free s l m post work peak :=
  ⟨_,_,_,_,_,run,ok,time,space⟩

theorem ofPlain {Q : Flow w → DataMemory w → List (Access w) → Prop}
    (h : Logic.Contract p.table e.ρ free s l m Q work peak) :
    Contract p e free s l m
      (fun flow t xs => Q flow t (accesses xs) ∧ requests xs = []) work peak := by
  obtain ⟨_,_,_,run,hQ,ht,hs⟩ := h
  exact ofEval (Eval.ofPlain run) (by simp [hQ]) ht hs

theorem consequence {Q : Post d w} {work' peak' : Nat}
    (h : Contract p e free s l m post work peak)
    (post' : ∀ flow t xs, post flow t xs → Q flow t xs)
    (time : work ≤ work') (space : peak ≤ peak') :
    Contract p e free s l m Q work' peak' := by
  obtain ⟨_,_,_,_,_,run,hp,ht,hs⟩ := h
  exact ofEval run (post' _ _ _ hp) (ht.trans time) (hs.trans space)

/-- Sequences preserve the entire ordered trace on both ordinary continuation
    and early return. -/
theorem sequence {middle : Locals w → DataMemory w → Log d w → Prop} {k q : Nat}
    (first : Contract p e free a l m
      (fun flow r xs => match flow with
        | .next u => middle u r xs
        | _ => post flow r xs) work peak)
    (second : ∀ u r xs, middle u r xs →
      Contract p e free b u r (fun f t ys => post f t (xs++ys)) k q) :
    Contract p e free (.seq a b) l m post (work+k) (max peak q) := by
  obtain ⟨flow,r,xs,_,_,run,hp,ht,hs⟩ := first
  cases flow with
  | next u =>
    obtain ⟨_,_,_,_,_,run',hp',ht',hs'⟩ := second u r xs hp
    exact ofEval (.sequence run run') hp' (by omega) (by omega)
  | returned | exhausted => exact ofEval (.sequenceStop run (by trivial)) hp (by omega) (by omega)

theorem ifTrue {c : Condition} (test : c.eval l = .ok true)
    (yes : Contract p e free a l m post work peak) :
    Contract p e free (.ite c a b) l m post (conditionCost c+1+work) peak := by
  obtain ⟨_,_,_,_,_,run,hp,ht,hs⟩ := yes
  exact ofEval (.ifTrue test run) hp (by omega) hs

theorem ifFalse {c : Condition} (test : c.eval l = .ok false)
    (no : Contract p e free b l m post work peak) :
    Contract p e free (.ite c a b) l m post (conditionCost c+2+work) peak := by
  obtain ⟨_,_,_,_,_,run,hp,ht,hs⟩ := no
  exact ofEval (.ifFalse test run) hp (by split <;> omega) hs

theorem call {callee dst : Nat} {f : RamLang.Function} {as : List Atom} {values : List (Word w)}
    {Q : Word w → DataMemory w → Log d w → Prop}
    (lookup : p.table.functions[callee]? = some f) (regular : callee ≠ p.id)
    (args : as.mapM (Atom.eval l) = .ok values)
    (arity : values.length = f.parameters.length) (room : f.frameSize ≤ free)
    (body : Contract p e (free-f.frameSize) f.body
      (values.map some ++ List.replicate f.locals.length none) m
      (fun flow t xs => ∃ v, flow = .returned v ∧ Q v t xs) work peak)
    (finish : ∀ v t xs, Q v t xs → ∃ u, writeLocal l dst v = .ok u ∧ post (.next u) t xs) :
    Contract p e free (.call dst callee as) l m post
      ((arguments 0 as).length+10+work) (f.frameSize+peak) := by
  obtain ⟨_,_,_,_,_,run,⟨v,rfl,hq⟩,ht,hs⟩ := body
  obtain ⟨_,assign,hp⟩ := finish v _ _ hq
  exact ofEval (.call lookup regular args arity room run assign) hp (by omega) (by omega)

theorem norm {a : Atom} {dst : Nat} {ptr : Word w} {u : Locals w}
    (arg : a.eval l = .ok ptr) (room : normDecl.frameSize ≤ free)
    (valid : Valid e m ptr) (assign : writeLocal l dst (reply e m ptr) = .ok u)
    (finish : post (.next u) m [.norm (request e m ptr)]) :
    Contract p e free (.call dst p.id [a]) l m post
      ((arguments 0 [a]).length+10+normBodyWork) normDecl.frameSize :=
  ofEval (.norm arg room valid assign) finish le_rfl le_rfl

/-- A decreasing measure can depend on the prior requests. Recording the
    prefix in I preserves the ordering of all effects across iterations. -/
theorem loop {c : Condition} (I : Nat → Locals w → DataMemory w → Log d w → Prop)
    (budget iteration : Nat → Nat)
    (test : ∀ n u r xs, I n u r xs → ∃ v, c.eval u = .ok v)
    (exit : ∀ n u r xs, I n u r xs → c.eval u = .ok false → post (.next u) r xs)
    (base : ∀ n, conditionCost c+2 ≤ budget n)
    (stop : ∀ n, conditionCost c+1+iteration n ≤ budget n)
    (decrease : ∀ n k, k < n → conditionCost c+2+iteration n+budget k ≤ budget n)
    (body : ∀ n u r xs, I n u r xs → c.eval u = .ok true →
      Contract p e free a u r (fun flow t ys => match flow with
        | .next out => ∃ k, k < n ∧ I k out t (xs++ys)
        | .returned v => post (.returned v) t (xs++ys)
        | .exhausted => False) (iteration n) peak) :
    ∀ n u r xs, I n u r xs →
      Contract p e free (.while c a) u r
        (fun flow t ys => post flow t (xs++ys)) (budget n) peak := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u r xs inv
    obtain ⟨v,hv⟩ := test n u r xs inv
    cases v with
    | false => exact ofEval (.whileFalse hv) (by simpa using exit n u r xs inv hv) (base n) (by omega)
    | true =>
      obtain ⟨flow,t,ys,_,_,run,hp,ht,hs⟩ := body n u r xs inv hv
      cases flow with
      | next out =>
        obtain ⟨k,hk,inv'⟩ := hp
        obtain ⟨_,_,_,_,_,tail,hp',ht',hs'⟩ := ih k hk out t (xs++ys) inv'
        exact ofEval (.whileContinue hv run tail) (by simpa using hp')
          (by have := decrease n k hk; omega) (by omega)
      | returned _ => exact ofEval (.whileStop hv run (by trivial)) hp (by have := stop n; omega) hs
      | exhausted => contradiction

end Contract
end NormANN.Source.Port
