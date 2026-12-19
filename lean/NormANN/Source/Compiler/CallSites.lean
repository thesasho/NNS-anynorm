import RamLang.Compiler.Metadata
import RamLang.Compiler.Proofs.Linking

namespace NormANN.Source.Stack
open RamLang RamLang.Compiler RamLang.ABI

/-- Every syntactic call, including a tail call or one in an untaken branch,
    must contain the full frame setup and result spill. Every return runs
    the ordinary epilogue ending in jumpReg. -/
def Sites (code : WordRam.Program registers) (frames entries : Nat → Nat)
    (exhausted : Nat) (pc : Nat) : Stmt → Prop
  | .skip | .primitive _ => True
  | .seq a b => Sites code frames entries exhausted pc a ∧
      Sites code frames entries exhausted (pc + size a) b
  | .ite c a b =>
      let no := pc + conditionCost c + 1
      Sites code frames entries exhausted (no + size b + 1) a ∧
      Sites code frames entries exhausted no b
  | .while c a => Sites code frames entries exhausted (pc + conditionCost c + 2) a
  | .call dst callee args =>
      CodeAt code pc (callSetup (frames callee) (entries callee) exhausted args) ∧
      CodeAt code (pc + (arguments 0 args).length + 6) (spill dst result)
  | .ret x => CodeAt code (pc + (atom result x).length) epilogue

theorem lower_sites {code : WordRam.Program registers} {frames entries : Nat → Nat}
    {exhausted pc : Nat} {s : Stmt}
    (h : CodeAt code pc (lower frames entries exhausted pc s)) :
    Sites code frames entries exhausted pc s := by
  induction s generalizing pc with
  | skip | primitive => trivial
  | call => exact call_parts h
  | ret => exact h.suffix
  | «while» _ _ ih => exact ih (while_parts h).2.1
  | seq a b ha hb =>
    exact ⟨ha h.prefix, hb (by simpa only [lower_length] using h.suffix)⟩
  | ite c a b ha hb =>
    let test := atom left c.left ++ atom right c.right
    let no := pc + test.length + 1
    let yes := no + size b + 1
    change CodeAt code pc (((test ++ [.branch c.comparison (.reg left) (.reg right) yes]) ++
      lower frames entries exhausted no b ++ [.jump (yes + size a)]) ++
      lower frames entries exhausted yes a) at h
    constructor
    · apply ha
      simpa only [yes,no,test,conditionCost,List.length_append,List.length_cons,List.length_nil,
        lower_length,Nat.zero_add,Nat.add_assoc] using h.suffix
    · apply hb
      simpa only [no,test,conditionCost,List.length_append,List.length_cons,List.length_nil,
        Nat.add_assoc] using h.prefix.prefix.suffix

def entryPC (c : CompiledProgram) (i : Nat) :=
  (c.functions[i]?.map FunctionLayout.entry).getD 0

def frameWords (p : RamLang.Program) (i : Nat) :=
  (p.functions[i]?.map RamLang.Function.frameSize).getD 0

/-- The result applies to the final linked array. All callers resolve a
    function ID through the same entryPC map. -/
theorem compiled_sites {p : RamLang.Program} {c : CompiledProgram}
    (ok : compile p = .ok c) {i : Nat} {f : RamLang.Function}
    (hf : p.functions[i]? = some f) :
    CodeAt c.code (entryPC c i) prologue ∧
    Sites c.code (frameWords p) (entryPC c) c.exhaustion (entryPC c i + 2) f.body := by
  have h := (compile_linked ok i f hf).2
  exact ⟨h.prefix, lower_sites h.suffix⟩

private theorem afterStart (fs : List RamLang.Function) (pc : Nat)
    (l : FunctionLayout) (h : l ∈ layouts pc fs) : pc ≤ l.entry := by
  induction fs generalizing pc with
  | nil => simp [layouts] at h
  | cons f fs ih =>
    rw [layouts,List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.le_refl _
    · have := ih _ h
      omega

private theorem ordered (fs : List RamLang.Function) (pc : Nat) :
    (layouts pc fs).Pairwise (fun a b => a.entry < b.entry ∧ a.entry + a.extent ≤ b.entry) := by
  induction fs generalizing pc with
  | nil => simp [layouts]
  | cons f fs ih =>
    rw [layouts,List.pairwise_cons]
    refine ⟨?_, ih _⟩
    intro b hb
    have h := afterStart _ _ _ hb
    simp only [prologue,List.length_cons,List.length_nil] at *
    omega

theorem distinct_bodies {p : RamLang.Program} {c : CompiledProgram}
    (ok : compile p = .ok c) :
    c.functions.Pairwise (fun a b => a.entry < b.entry ∧ a.entry + a.extent ≤ b.entry) := by
  rw [compile_layouts ok]
  exact ordered ..

end NormANN.Source.Stack
