import NormANN.QPath
namespace NormANN.Asm
open WordRam Exp
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

def seekInit := (assign 20 0).seq (assign 21 (var 17))
def seekNext := (assign 15 (var 20)).seq ((assign 17 (var 17+var 12)).seq (assign 16 (var 16-1)))
def seek := seekInit.seq (path.seq seekNext)
def seekGuard := mux .eq (var 15) 0 (var 16) 0
def lookupLoop := repeatWhile seekGuard seek
def seekTime (n d k : ℕ) := 2+(pathTime d k (height n)+3)

variable {m t : Store w} {c : Context d w} {S : Setup d} {N : John d}
  {P : Fin n → Tuple d} {q : Tuple d} {a : ℕ} {hw : 10*digits d S.k ≤ w}

theorem seek_run (h : Query c m S N P q) {tree : S.Tree n}
    (placed : Placed m.data S hw (retained n d S.k) n a tree) (ht : tree.depth ≤ height n)
    (ha : m.loc 17 = word w a) (hl : m.loc 12 = word w (treeWords n d S.k))
    (hr : m.loc 16 = word w (r+1)) :
    ∃ t, Steps c seek m t (seekTime n d S.k) ∧ Front m t 15 (edge S n) ∧
      t.loc 15 = resultId w (S.search P q tree) ∧ t.loc 16 = word w r ∧
      t.loc 17 = word w (a+treeWords n d S.k) := by
  let x := m.set 20 0
  let y := x.set 21 (word w a)
  have h1 := Run.set c m 20 0 0 (by decide) rfl
  have h2 := Run.set c x 21 (var 17) (word w a) (by decide)
    ((Store.other _ 20 17 _ (by decide)).trans ha)
  have hy : Front m y 20 (edge S n) :=
    ((Keep.set m 20 0 (by decide : 20 ≤ (20:Slot).val)).save 21 _ (by decide)).front _
  obtain ⟨z,hz,hf,he⟩ := path_run (h.frame hy (by decide)) tree (a := a) placed
    (Store.here ..) ((Store.other _ 21 20 _ (by decide)).trans (Store.here ..))
  have hg := hy.trans hf le_rfl le_rfl
  let v := z.set 15 (resultId w (S.search P q tree))
  let t := v.set 17 (word w (a+treeWords n d S.k))
  have h3 := Run.set c z 15 (var 20) _ (by decide) he
  have h4 := Run.set c v 17 (var 17+var 12) (word w (a+treeWords n d S.k)) (by decide) (by
    unfold v
    rw [add_eval,var_eval,var_eval,Store.other _ 15 17 _ (by decide),Store.other _ 15 12 _ (by decide),
      hg.loc _ (by decide),ha,hg.loc _ (by decide),hl,word_add])
  have h5 := Run.set c t 16 (var 16-1) (word w r) (by decide) (by
    unfold t v
    rw [sub_eval,var_eval,Store.other _ 17 16 _ (by decide),Store.other _ 15 16 _ (by decide),
      hg.loc _ (by decide),hr,nat_eval,word_sub (r+1) 1 (by have := h.small; omega) (by omega),Nat.succ_sub_one])
  have run := (h1.seq h2).steps.seq (hz.seq (h3.seq (h4.seq h5)).steps)
  have g := (((hg.mono (by decide : 15 ≤ 20) le_rfl).save 15 _ (by decide) : Front m v 15 _).save
    17 (word w (a+treeWords n d S.k)) (by decide))
  refine ⟨_,run.weaken ?_,g.save 16 _ (by decide),?_,Store.here ..,?_⟩
  · unfold seekTime pathTime; gcongr
  · rw [Store.other _ 16 15 _ (by decide),Store.other _ 17 15 _ (by decide),Store.here]
  · rw [Store.other _ 16 17 _ (by decide),Store.here]

theorem seek_test (m : Store w) : seekGuard.eval m = if m.loc 15 = 0 then m.loc 16 else 0 := by
  rw [seekGuard,mux_eq,zero_eq,var_eval,var_eval]

theorem lookup_run (h : Query c m S N P q) (f : Fin j → S.Tree n)
    (hf : ∀ i, Placed m.data S hw (retained n d S.k) n (a+treeWords n d S.k*i.val) (f i))
    (ht : ∀ i, (f i).depth ≤ height n) (hn : n < modulus w) (hj : j < modulus w)
    (ha : m.loc 17 = word w a) (hl : m.loc 12 = word w (treeWords n d S.k))
    (hr : m.loc 16 = word w j) (hz : m.loc 15 = 0) :
    ∃ t, Steps c lookupLoop m t (j*(1+seekTime n d S.k)+1) ∧
      t.loc 15 = resultId w (firstSome (S.search P q) j f) := by
  induction j generalizing a m with
  | zero =>
    have hstop : seekGuard.eval m = 0 := by rw [seek_test,if_pos hz,hr]; rfl
    have run := Run.stop (c := c) (b := seek) (by decide) hstop
    simp only [zero_mul,zero_add]; exact ⟨_,run.steps,hz⟩
  | succ j ih =>
    have guard : seekGuard.eval m ≠ 0 := by
      rw [seek_test,if_pos hz,hr]; exact word_ne (by omega) hj
    have h0 := hf 0
    simp only [Fin.val_zero,mul_zero,add_zero] at h0
    obtain ⟨s,hs,hk,he,hr',ha'⟩ := seek_run h h0 (ht 0) ha hl hr
    rw [firstSome]
    cases ho : S.search P q (f 0) with
    | some i =>
      rw [ho] at he
      have hi : s.loc 15 ≠ 0 := by
        rw [he]; exact word_ne (n := i.val+1) (by omega) (by omega)
      have hstop : seekGuard.eval s = 0 := by rw [seek_test,if_neg hi]
      have run := Steps.more (by decide) guard hs (Run.stop (by decide) hstop).steps
      exact ⟨_,run.weaken (by rw [Nat.succ_mul]; omega),he⟩
    | none =>
      rw [ho] at he
      have ht' (i : Fin j) : Placed s.data S hw (retained n d S.k) n
          (a+treeWords n d S.k+treeWords n d S.k*i.val) (f i.succ) := by
        have h1 := (hf i.succ).frame le_rfl (fun k _ hb => hk.data _ (hb.trans_le h.reserve))
        rw [Fin.val_succ,Nat.mul_succ,add_comm (treeWords _ _ _ * _),← add_assoc] at h1
        exact h1
      obtain ⟨t,hu,hv⟩ := ih (h.frame hk le_rfl) (fun i => f i.succ) ht'
        (fun i => ht i.succ) (by omega) ha' ((hk.loc _ (by decide)).trans hl) hr' he
      have run := Steps.more (by decide) guard hs hu
      exact ⟨_,run.weaken (by rw [Nat.succ_mul]; omega),hv⟩

end NormANN.Asm
