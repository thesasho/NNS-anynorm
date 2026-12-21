import NormANN.Source.Algorithm.Query
import NormANN.Source.Proof.Public
import NormANN.Source.Proof.Path

namespace NormANN.Source
open WordRam RamLang Port
set_option maxRecDepth 60000
set_option maxHeartbeats 25000000

def queryTable := Port.link Algorithm.query "query" (acyclic := by
  unfold Stack.analyze
  dsimp only
  rw [ite_eq_left]
  · rfl
  · decide +kernel)
def queryStack := 244
def queryProgram := Adapter.image queryTable false queryStack

namespace Query

def lookupFn := Algorithm.query.functions[36]'(by decide)
def entryFn := Algorithm.query.functions[37]'(by decide)

structure Routines (p : Port.Program) : Prop extends path : Library p where
  lookupFn : p.table.functions[36]? = some Query.lookupFn

theorem library : Routines queryTable := by
  have h : Includes queryTable Algorithm.query := Includes.here rfl
  have p : Includes queryTable Algorithm.path := h.base
  exact ⟨⟨p.base.solver rfl,p.get 35⟩,h.get 36⟩

theorem entry : queryTable.table.functions[queryTable.table.entry]? = some entryFn := by rfl
theorem regular : queryTable.table.entry ≠ queryTable.id := by decide +kernel
theorem capacity :
    (Stack.analyze queryTable.table).toOption.map (·[37]?) = some (some queryStack) := by
  rw [queryTable.acyclic]
  decide +kernel

theorem small : queryProgram.code.size ≤ 65536 ∧
    (queryTable.layout 3).all (fun l => l.frameWords ≤ 65536) = true := by decide +kernel

theorem fits {s : Shape} (h : s.Room) : queryTable.FitsAt 3 queryProgram s.w := by
  have big : 65536 < modulus s.w := by
    have := s.bit_pos
    unfold Shape.Room at h
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 16 < s.w)
  exact ⟨small.1.trans_lt big,fun l hl =>
    lt_of_le_of_lt (of_decide_eq_true ((List.all_eq_true.mp small.2) l hl)) big⟩

end Query
end NormANN.Source
