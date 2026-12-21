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

end Contract

end NormANN.Source.Port
