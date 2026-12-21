import NormANN.Tree
namespace NormANN.Setup
noncomputable section
variable {S : Setup d} {P : Fin n → Tuple d}

theorem tree_size (S : Setup d) (P : Fin n → Tuple d)
    (t : ℕ) (X : Group n) (u : S.Tape n t) (ht : Enough X.card t) :
    let tree := S.grow P t X u
    tree.count ≤ 2*X.card - 1 ∧ tree.depth ≤ t ∧ ∀ j, tree.volume j ≤ X.card := by
  induction t generalizing X with
  | zero =>
    simp [Enough] at ht
    have he : X.card = 0 := by simp [ht]
    simp only [grow,Tree.count,Tree.depth,he,↓reduceIte]
    exact ⟨le_rfl,le_rfl,fun j => by cases j <;> simp [Tree.volume]⟩
  | succ t ih =>
    dsimp only
    rw [grow]
    split
    · rename_i hx
      have hp := hx.card_pos
      split
      · refine ⟨?_,?_,fun j => ?_⟩
        · rw [Tree.count]; omega
        · rw [Tree.depth]; omega
        · cases j <;> simp only [Tree.volume] <;> omega
      · cases he : S.node P X (u 0) with
        | none =>
          refine ⟨?_,?_,fun j => ?_⟩
          · rw [Tree.count]; split <;> omega
          · rw [Tree.depth]; split <;> omega
          · cases j <;> simp [Tree.volume]
        | some r =>
          have hs := node_shrinks hx he
          have sub (b : Bool) := ih (S.child P X r b) (fun i => u i.succ) (hs.enough P b ht)
          have hl := hs.strict P hx false
          have hr := hs.strict P hx true
          have hc := children P X r
          obtain ⟨la,lb,lc⟩ := sub false
          obtain ⟨ra,rb,rc⟩ := sub true
          refine ⟨?_,?_,fun j => ?_⟩
          · simp only [Tree.count]; omega
          · simp only [Tree.depth]; omega
          · cases j with
            | zero => exact le_rfl
            | succ j => exact (Nat.add_le_add (lc j) (rc j)).trans hc
    · exact ⟨by simp [Tree.count],by simp [Tree.depth],fun j => by cases j <;> simp [Tree.volume]⟩

theorem total_volume (S : Setup d) (P : Fin n → Tuple d) (u : S.Tape n (height n)) :
    ∑ j ∈ Finset.range (height n), (S.grow P (height n) Finset.univ u).volume j ≤
      height n*n := by
  have he : (Finset.univ : Group n).card = n := by simp
  have h := S.tree_size P (height n) Finset.univ u (by rw [he]; exact enough n)
  simpa using! Finset.sum_le_card_nsmul (Finset.range (height n)) _
    _ (fun j _ => h.2.2 j)

end
end NormANN.Setup
