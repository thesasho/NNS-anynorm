import NormANN.Coordinates
namespace NormANN.Asm
open Exp WordRam
set_option maxRecDepth 4096

def times (j : Slot) (limit : Exp) (body : Block) :=
  (assign j 0).seq (repeatWhile (limit-var j) (body.seq (assign j (var j+1))))

def duration (n k : ℕ) := 1+(n*(1+(k+1))+1)

theorem Run.times (c : Context d w) (m : Store w) (n k r : ℕ)
    (j : Slot) (limit : Exp) (body : Block)
    (hn : n < modulus w) (hl : (limit-var j).Small)
    (I : ℕ → Store w → Prop) (init : I 0 (m.set j 0))
    (size : ∀ i s, I i s → limit.eval s = word w n)
    (step : ∀ i : Fin n, ∀ s, I i.val s → s.loc j = word w i.val →
      ∃ t, Run c body s t k r ∧ t.loc j = word w i.val ∧ I (i.val+1) (t.set j (word w (i.val+1)))) :
    ∃ t, Run c (Asm.times j limit body) m t (duration n k) (n*r) ∧ I n t := by
  let J := fun i s => I i s ∧ s.loc j = word w i
  have hj : J 0 (m.set j 0) := ⟨init,Store.here ..⟩
  have hguard (i : ℕ) (s : Store w) (h : J i s) (hi : i ≤ n) :
      (limit-var j).eval s = word w (n-i) := by
    rw [sub_eval,size i s h.1,var_eval,h.2,word_sub _ _ (by omega) hi]
  have hbody (i : ℕ) (hi : i < n) (s : Store w) (h : J i s) :
      (limit-var j).eval s ≠ 0 ∧ ∃ t,
        Run c (body.seq (Asm.assign j (var j+1))) s t (k+1) r ∧ J (i+1) t := by
    refine ⟨by rw [hguard i s h hi.le]; exact word_ne (by omega) (by omega),?_⟩
    obtain ⟨t,ht,he,hu⟩ := step ⟨i,hi⟩ s h.1 h.2
    have ha := Run.set c t j (var j+1) (word w (i+1))
      (by exact (by decide : (var 0 + 1).Small))
      (by rw [add_eval,var_eval,he,nat_eval,word_add])
    exact ⟨_,ht.seq ha,hu,Store.here ..⟩
  obtain ⟨t,ht,he,_⟩ := Run.loop J n hl hj hbody (fun s hs => by rw [hguard n s hs le_rfl, Nat.sub_self]; rfl)
  have h0 := Run.set c m j 0 0 (by decide) rfl
  have hr := h0.seq ht
  rw [zero_add] at hr
  exact ⟨t,hr,he⟩

def folded {α : Type} (f : α → Fin n → α) (z : α) (i : ℕ) :=
  ((List.finRange n).take i).foldl f z

@[simp] theorem folded_zero {α : Type} (f : α → Fin n → α) (z : α) :
    folded f z 0 = z := rfl

theorem folded_step {α : Type} (f : α → Fin n → α) (z : α) (i : Fin n) :
    folded f z (i.val+1) = f (folded f z i.val) i := by
  unfold folded
  rw [List.take_succ_eq_append_getElem (show i.val < (List.finRange n).length by simp),
    List.foldl_append,List.getElem_finRange]; rfl

@[simp] theorem folded_all {α : Type} (f : α → Fin n → α) (z : α) :
    folded f z n = (List.finRange n).foldl f z := by
  unfold folded; rw [List.take_of_length_le (by simp)]

end NormANN.Asm
