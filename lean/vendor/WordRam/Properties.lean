import WordRam.Execution

namespace WordRam

/-- Cells not written by a step are preserved, even if they were read. -/
theorem step_frame (hs : Step p rho s t event)
    (ha : a ∉ event.toList.filterMap Access.writeAddress) : t.mem a = s.mem a := by
  unfold Step step at hs
  cases hi : p[s.pc]? with
  | none => simp [hi] at hs
  | some i =>
    cases i <;> simp only [hi, StepResult.next.injEq] at hs
    all_goals try { cases hs }
    all_goals rcases hs with ⟨rfl, rfl⟩
    all_goals try rfl
    simp only [Option.toList_some, List.filterMap_cons, Access.writeAddress,
      List.filterMap_nil, List.mem_singleton] at ha
    exact update_other _ _ _ _ ha

theorem run_frame (p : Program R) (rho : RandomMemory w) (fuel : Nat) (s : State w R)
    (a : Addr w) (ha : a ∉ (run p rho fuel s).trace.filterMap Access.writeAddress) :
    (run p rho fuel s).state.mem a = s.mem a := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    cases hs : step p rho s with
    | fault f => simp [run, hs]
    | halt => simp [run, hs]
    | next t event =>
      have hh : a ∉ event.toList.filterMap Access.writeAddress ∧
          a ∉ (run p rho fuel t).trace.filterMap Access.writeAddress := by
        simpa [run, hs, RunResult.prepend, List.filterMap_append, List.mem_append,
          not_or] using ha
      simpa only [run, hs, RunResult.prepend] using
        (ih t hh.2).trans (step_frame hs hh.1)

theorem step_random_agreement (p : Program R) (rho rho' : RandomMemory w) (s : State w R)
    (h : ∀ a v, Access.randomRead a v ∈ (step p rho s).accesses → rho' a = rho a) :
    step p rho' s = step p rho s := by
  unfold step at h ⊢
  cases hi : p[s.pc]? with
  | none => rfl
  | some i =>
    cases i
    all_goals try rfl
    rename_i d addr
    have he := h (addr.eval s.regs) (rho (addr.eval s.regs)) (by
      simp [hi, StepResult.accesses])
    dsimp only
    rw [he]

end WordRam
