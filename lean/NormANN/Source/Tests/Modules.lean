import NormANN.Source.Programs
import NormANN.Source.Tests.Frontend

namespace NormANN.Source.Tests.Modules
open RamLang

-- A forward call within this extension and a call into the common table.
def build : Bundle := ram_module Constructor after Algorithm.wide {
  fn build(x) {
    return twice(x);
  }

  fn twice(x) {
    let next = carry(x, x, 16); -- a trailing comment
    return carry(next, x, 16);
  }
}

def query : Bundle := ram_module Lookup after Algorithm.wide {
  fn lookup(x) {
    /- Ignore this multiline comment, including /- a nested comment -/
       and a brace }. -/
    if (x == 0) {
      return 0;
    }

    -- Count the next call only once.
    return carry(x, 0, 16);
  }
}

def bp := build.link "build"
def qp := query.link "lookup"

theorem shared_lookup (i : Nat) (f : RamLang.Function) (h : Algorithm.wide.functions[i]? = some f) :
    bp.functions[i]? = some f ∧ qp.functions[i]? = some f := by
  constructor <;> apply Bundle.lookup_extend h

-- Both tables contain the original carry function, including its local slots.
example : bp.functions[0]? = Frontend.exampleProgram.functions[1]? := by rfl
example : qp.functions[0]? = bp.functions[0]? := by rfl

example : ∃ c, Compiler.compile bp = .ok c := by exact ⟨_, rfl⟩
example : ∃ c, Compiler.compile qp = .ok c := by exact ⟨_, rfl⟩

-- Five shared lines, seven construction lines and six query lines.
#guard (Report.collect Algorithm.wide build query).toOption.map Report.totals == some (12, 11, 18)
#guard (Report.collect build Algorithm.wide query).toOption.isNone
#guard (RamLang.check (build.program "missing")).toOption.isNone

/-- error: unknown function 'twice' -/
#guard_msgs in
#check ram_module Bad after query { fn use_helper(x) { return twice(x); } }

/-- error: duplicate function 'carry' -/
#guard_msgs in
#check ram_module Bad after Algorithm.wide { fn carry(x) { return x; } }

/-- error: function 'carry' expects 3 arguments, got 2 -/
#guard_msgs in
#check ram_module Bad after Algorithm.wide { fn use_helper(x) { return carry(x, 1); } }

end NormANN.Source.Tests.Modules
