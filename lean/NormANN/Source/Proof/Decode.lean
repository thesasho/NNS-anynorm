import NormANN.Source.Proof.Select

namespace NormANN.Source.Arithmetic
open WordRam RamLang Port Wide
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

variable {c : Context d w} {m : DataMemory w} {x o free : Nat} {a b : Digits w}

theorem overwrite (h : Output c o) :
    save o b (save o a m) = save o b m := by
  funext addr
  by_cases live : o ≤ addr.toNat ∧ addr.toNat < o+5
  · let i : Fin 5 := ⟨addr.toNat-o,by omega⟩
    have eq : word w (o+i.val) = addr := by
      rw [show o+i.val = addr.toNat by dsimp [i]; omega]
      simp [word]
    exact (eq ▸ (saved (m := save o a m) (a := b) h).get i :
      save o b (save o a m) addr = b i).trans
        (eq ▸ (saved (m := m) (a := b) h).get i : save o b m addr = b i).symm
  · have out : addr.toNat < o ∨ o+5 ≤ addr.toNat := by omega
    rw [save_frame h _ out,save_frame h _ out,save_frame h _ out]

theorem split_run (lib : Library c.p) (ho : Output c o) (room : 8 ≤ free)
    (u v z width : Word w) :
    Returns c free splitFn [word w o,u,v,z,width] m (word w o)
      (save o (splitWord width u v z) m) 256 8 := by
  apply Run.weaken
  · run_pure
    run_call lib.power with_id (by rw [lib.id]; decide) with_room room using (power_run _ _)
    run_pure
    run_call lib.power with_id (by rw [lib.id]; decide) with_room room using (power_run _ _)
    run_pure
    run_write (ho.write 0 (by decide)) eqn rfl
    run_math (word_add _ _)
    run_pure
    run_write (ho.write 1 (by decide)) eqn rfl
    iterate 3
      run_math (word_add _ _)
      run_pure
      run_pure
      run_write (ho.write _ (by decide)) eqn rfl
    exact Run.pure (.ret rfl)
  all_goals decide

theorem unit_run (lib : Library c.p) (ho : Output c o) (room : 31 ≤ free) (B : Word w) :
    Returns c free unitFn [word w o,B,word w w] m (word w o)
      (save o (scaleInput (word w w) B) m) 384 31 := by
  have r₁ : 8 ≤ free := by omega
  have r₂ : 23 ≤ free := by omega
  have sp := split_run (free := free-23) (m := m) lib ho (by omega)
    (Wide.power (word w w) B) (if B = word w w then 1 else 0) 0 (word w w)
  by_cases eq : B = word w w
  · apply Run.weaken
    · run_pure
      apply Run.seq
      · apply Run.branchTrue
        · change Except.ok (B == word w w) = _
          simp [eq]
        exact Run.pure (.primitive (event := none) rfl)
      run_call lib.power with_id (by rw [lib.id]; decide) with_room r₁ using (power_run _ _)
      rw [ite_eq_left eq] at sp
      run_call lib.splitFn with_id (by rw [lib.id]; decide) with_room r₂ using sp
      unfold scaleInput
      rw [ite_eq_left eq]
      exact Run.pure (.ret rfl)
    all_goals decide
  · apply Run.weaken
    · run_pure
      apply Run.seq
      · apply Run.branchFalse
        · change Except.ok (B == word w w) = _
          simp [eq]
        exact Run.pure .skip
      run_call lib.power with_id (by rw [lib.id]; decide) with_room r₁ using (power_run _ _)
      rw [ite_eq_right eq] at sp
      run_call lib.splitFn with_id (by rw [lib.id]; decide) with_room r₂ using sp
      unfold scaleInput
      rw [ite_eq_right eq]
      exact Run.pure (.ret rfl)
    all_goals decide

/-- All four encoded words are loaded before the first output store. -/
theorem input_run (lib : Library c.p) (hw : 5 < modulus w) (room : 31 ≤ free)
    (ho : Output c o) (src : Slice c x 4) (u : Fin 4 → Word w)
    (get : ∀ i : Fin 4, m (word w (x+i.val)) = u i) :
    Returns c free inputFn [word w o,word w x,word w w] m (word w o)
      (save o (input (word w w) u) m) 800 31 := by
  let digits := splitWord (word w w) (u 1) (u 2) (u 3)
  have r₁ : 23 ≤ free := by omega
  have r₂ : 16 ≤ free := by omega
  have sp := split_run (free := free-23) (m := m) lib ho (by omega) (u 1) (u 2) (u 3) (word w w)
  have neg := neg_run (free := free-16) hw ho (saved (m := m) (a := digits) ho) (.inl rfl)
  rw [overwrite ho] at neg
  have eq : (u 0).toNat = 0 ↔ u 0 = 0 :=
    ⟨fun h => BitVec.eq_of_toNat_eq h,fun h => by rw [h]; rfl⟩
  by_cases zero : u 0 = 0
  all_goals
    apply Run.weaken
    · run_read (src.read 0 (by decide)) eqn (get 0)
      run_math (word_add _ _)
      run_read (src.read 1 (by decide)) eqn (get 1)
      run_math (word_add _ _)
      run_read (src.read 2 (by decide)) eqn (get 2)
      run_math (word_add _ _)
      run_read (src.read 3 (by decide)) eqn (get 3)
      run_call lib.splitFn with_id (by rw [lib.id]; decide) with_room r₁ using sp
      apply Run.seq
      · first
        | apply Run.branchFalse
          · change Except.ok (u 0 != (0 : Word w)) = _
            solve | simp [zero]
          exact Run.pure .skip
        | apply Run.branchTrue
          · change Except.ok (u 0 != (0 : Word w)) = _
            exact congrArg Except.ok (bne_iff_ne.mpr zero)
          run_pure
          exact Run.call lib.linear (by rw [lib.id]; decide) rfl rfl r₂ neg rfl
      unfold input
      dsimp only
      first | rw [ite_eq_left (eq.mpr zero)] | rw [ite_eq_right (mt eq.mp zero)]
      exact Run.pure (.ret rfl)
    all_goals decide

end NormANN.Source.Arithmetic
