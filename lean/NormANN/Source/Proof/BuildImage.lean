import NormANN.Source.Algorithm.Build
import NormANN.Source.Proof.Public
import NormANN.Source.Proof.Grow

namespace NormANN.Source
open WordRam RamLang Port
set_option maxRecDepth 60000
set_option maxHeartbeats 25000000

def buildTable := Port.link Algorithm.builder "build" (acyclic := by
  unfold Stack.analyze
  dsimp only
  rw [ite_eq_left]
  · rfl
  · decide +kernel)
def buildStack := 345
def buildProgram := Adapter.image buildTable true buildStack

namespace Build

def initFn := Algorithm.builder.functions[47]'(by decide)
def treeFn := Algorithm.builder.functions[48]'(by decide)
def entryFn := Algorithm.builder.functions[49]'(by decide)

structure Routines (p : Port.Program) : Prop extends tree : Trees p where
  initFn : p.table.functions[47]? = some Build.initFn
  treeFn : p.table.functions[48]? = some Build.treeFn

theorem library : Routines buildTable := by
  have h : Includes buildTable Algorithm.builder := Includes.here rfl
  exact ⟨trees h.base rfl,h.get 47,h.get 48⟩

theorem entry : buildTable.table.functions[buildTable.table.entry]? = some entryFn := by rfl
theorem regular : buildTable.table.entry ≠ buildTable.id := by decide +kernel
theorem stack_bound :
    (Stack.analyze buildTable.table).toOption.map (·[49]?) = some (some buildStack) := by
  rw [buildTable.acyclic]
  decide +kernel

theorem small : buildProgram.code.size ≤ 65536 ∧
    (buildTable.layout 3).all (fun l => l.frameWords ≤ 65536) = true := by decide +kernel

theorem fits {s : Shape} (h : s.Room) : buildTable.FitsAt 3 buildProgram s.w := by
  have big : 65536 < modulus s.w := by
    have := s.bit_pos
    unfold Shape.Room at h
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 16 < s.w)
  exact ⟨small.1.trans_lt big,fun l hl =>
    lt_of_le_of_lt (of_decide_eq_true ((List.all_eq_true.mp small.2) l hl)) big⟩

end Build
end NormANN.Source
