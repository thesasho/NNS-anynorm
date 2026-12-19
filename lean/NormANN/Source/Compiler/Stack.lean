import RamLang.Compiler.Link
import RamLang.Compiler.Resources

namespace NormANN.Source.Stack
open RamLang RamLang.Compiler

/-- Additional simultaneous frame words. Repeated loop visits reuse the same stack. -/
def need (cost : Nat → Nat) : Stmt → Nat
  | .seq a b | .ite _ a b => max (need cost a) (need cost b)
  | .while _ a => need cost a
  | .call _ id _ => cost id
  | _ => 0

def words (table : Array Nat) (id : Nat) := table[id]?.getD 0

def step (p : RamLang.Program) (table : Array Nat) : Array Nat :=
  p.functions.map fun f => f.frameSize + need (words table) f.body

/-- Start at zero and add one level of callees per round. At most n levels
    are possible along an acyclic path in a table of n functions. -/
def levels (p : RamLang.Program) : Nat → Array Nat
  | 0 => #[]
  | n+1 => step p (levels p n)

/-- A checked fixed point ranks each caller strictly above every callee.
    Function validity, including indices, is checked by the ordinary compiler. -/
def analyze (p : RamLang.Program) : Except String (Array Nat) :=
  let table := levels p p.functions.size
  if table = step p table then .ok table
  else .error "cyclic RamLang call graph"

variable {p : RamLang.Program} {table : Array Nat}

theorem equation (ok : analyze p = .ok table) {id : Nat} {f : RamLang.Function}
    (hf : p.functions[id]? = some f) :
    words table id = f.frameSize + need (words table) f.body := by
  unfold analyze at ok
  dsimp only at ok
  split at ok
  · rename_i h
    cases ok
    conv => lhs; unfold words; rw [h]
    simp only [step,Array.getElem?_map,hf,Option.map_some,Option.getD_some]
  · contradiction

/-- An edge can occur inside an untaken branch or a loop. -/
def calls (i : Nat) : Stmt → Prop
  | .seq a b | .ite _ a b => calls i a ∨ calls i b
  | .while _ a => calls i a
  | .call _ j _ => i = j
  | _ => False

theorem child_le {i : Nat} {s : Stmt} (edge : calls i s) (cost : Nat → Nat) :
    cost i ≤ need cost s := by
  induction s with
  | seq _ _ a b | ite _ _ _ a b =>
    rcases edge with h | h
    · exact Nat.le_trans (a h) (Nat.le_max_left ..)
    · exact Nat.le_trans (b h) (Nat.le_max_right ..)
  | «while» _ _ ih => exact ih edge
  | call =>
    simp only [calls] at edge
    subst i
    exact Nat.le_refl _
  | _ => contradiction

/-- The computed word counts supply a checked topological order even for
    forward references. A directed cycle would strictly decrease back to itself. -/
theorem decreases (ok : analyze p = .ok table) {i j : Nat} {f : RamLang.Function}
    (hf : p.functions[i]? = some f) (edge : calls j f.body) :
    words table j < words table i := by
  rw [equation ok hf]
  have h := child_le edge (words table)
  unfold RamLang.Function.frameSize
  omega

/-- The bound excludes exhaustion and covers actual peak use even on early returns. -/
theorem sufficient (ok : analyze p = .ok table)
    {free : Nat} {rho : WordRam.RandomMemory w} {s : Stmt} {l : Locals w}
    {m m' : WordRam.DataMemory w} {flow : Flow w} {trace : List (WordRam.Access w)}
    (d : Evaluation p rho free s l m flow m' trace)
    (h : need (words table) s ≤ free) :
    flow ≠ .exhausted ∧ extraStack d ≤ need (words table) s := by
  induction d with
  | skip | primitive | ret | whileFalse => simp [extraStack]
  | sequence _ _ ia ib | whileContinue _ _ _ ia ib =>
    simp only [need,extraStack] at *
    constructor
    · exact (ib (by omega)).1
    · have := (ia (by omega)).2
      have := (ib (by omega)).2
      omega
  | sequenceStop _ _ ih | ifTrue _ _ ih | ifFalse _ _ ih | whileStop _ _ _ ih =>
    simp only [need,extraStack] at *
    exact ⟨(ih (by omega)).1,Nat.le_trans (ih (by omega)).2 (by omega)⟩
  | call hf _ _ _ _ _ ih =>
    rw [need, equation ok hf] at h
    rw [need, equation ok hf,extraStack]
    exact ⟨by simp,Nat.add_le_add_left (ih (by omega)).2 _⟩
  | callExhausts hf _ _ _ _ =>
    rw [need,equation ok hf] at h
    omega
  | callBodyExhausts hf _ _ _ _ _ ih =>
    rw [need,equation ok hf] at h
    exact ((ih (by omega)).1 rfl).elim

/-- Link an ANN entry only after checking its call graph. RamLang itself
    continues to support recursive programs outside this interface. -/
def link (source : RamLang.Program) : Except String (CompiledProgram × Array Nat) := do
  let table ← analyze source
  match compile source with
  | .ok c => return (c, table)
  | .error e => throw s!"RamLang compilation failed {repr e}"

theorem link_ok {c : CompiledProgram} (h : link p = .ok (c,table)) :
    compile p = .ok c ∧ analyze p = .ok table := by
  cases ha : analyze p <;> cases hc : compile p <;>
    simp [link,ha,hc,bind,Except.bind,pure,Except.pure,throw] at h
  all_goals simp_all

end NormANN.Source.Stack
