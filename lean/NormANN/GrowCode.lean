import NormANN.Traversal
namespace NormANN.Asm
open WordRam Exp
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

def price (d k : ℕ) := nodeTime d k 1 + 100
def growTime (d k sz t : ℕ) := ((3*t+1)*sz+1)*price d k

theorem node_price (d k sz : ℕ) : nodeTime d k sz + 30 ≤ (sz+1)*price d k := by
  have he : nodeTime d k sz + sz*nodeTime d k 0 = sz*nodeTime d k 1 + nodeTime d k 0 := by
    unfold nodeTime drawTime selectTime decisionTime passTime scatterTime
    ring
  have hm : nodeTime d k 0 ≤ nodeTime d k 1 := by
    unfold nodeTime drawTime selectTime decisionTime passTime scatterTime
    gcongr <;> decide
  unfold price; nlinarith

theorem grow_price (d k t : ℕ) (hs : 2 ≤ sz) (hc : x+y ≤ sz) :
    (nodeTime d k sz + 30) + (growTime d k x t + growTime d k y t) ≤ growTime d k sz (t+1) := by
  refine (Nat.add_le_add_right (node_price ..) _).trans ?_
  unfold growTime
  rw [← add_mul,← add_mul]
  apply Nat.mul_le_mul_right
  nlinarith [Nat.mul_le_mul_left (3*t+1) hc]

theorem grow_min (d k sz t : ℕ) : 30 ≤ growTime d k sz t := by
  exact le_trans (by unfold price; omega : 30 ≤ price d k) (Nat.le_mul_of_pos_left _ (by omega))

def Layered (c : Context d w) (S : Setup d) (j : ℕ) (u : S.Tape n t) :=
  ∀ i, BlockAt c S (j+blockSpan d S.k*i.val) (u i)

variable {c : Context d w} {m : Store w} {S : Setup d} {N : John d} {P : Fin n → Tuple d}
  {X : Group n} {u : S.Tape n (t+1)}

theorem Layered.tail (h : Layered c S j u) :
    Layered c S (j+blockSpan d S.k) (fun i : Fin t => u i.succ) := by
  intro i
  have he := h i.succ
  rw [Fin.val_succ,Nat.mul_succ,add_comm (blockSpan _ _ * _),← add_assoc] at he
  exact he

theorem large_iff (h : Task c m S N P X a src dst) : large.eval m ≠ 0 ↔ 1 < X.card := by
  have hc := h.toBuilder.ids_fit X
  have hw : 1 < modulus w := lt_trans (by have := h.cap.width; omega : 1 < w) Nat.lt_two_pow_self
  simp only [large,eval,Comparison.test,h.length,word_toNat_of_lt hw,
    word_toNat_of_lt (by omega : X.card < modulus w),decide_eq_true_eq]
  split
  next hh => exact iff_of_true (word_ne (w := w) (n := 1) (by decide) hw) hh
  next hh => exact iff_of_false (fun hn => hn rfl) hh

theorem empty_run (h : Queued c m S N P X a src dst j next)
    (hw : 10*digits d S.k ≤ w) (hx : X.card = 0) (t : ℕ) :
    Built c m S hw (.fail (n := n) 0) a src dst X.card next (growTime d S.k X.card t) := by
  obtain ⟨s,hs,hk,ht,_,hn⟩ := open_run h
  obtain ⟨v,hv,hg,hp,he⟩ := fail_run ht h.zone hn 0 hw
  have hl : large.eval s = 0 := by by_contra ne; have := (large_iff ht).mp ne; omega
  have hz : (var 22).eval s = 0 := by rw [var_eval,ht.length,hx]; rfl
  have run := hs.seq (Steps.no (a := expandJob) (by decide) hl (Steps.no (a := leafJob) (by decide) hz hv))
  exact ⟨_,(Progress.one run h.nonzero).weaken (le_trans (by decide : 10 ≤ 30) (grow_min ..)),
    (((hk.mono (by decide : 17 ≤ 20)).front _).writes _).trans hg le_rfl,hp,he⟩

theorem one_run (h : Queued c m S N P X a src dst j next)
    (hw : 10*digits d S.k ≤ w) (hx : X.Nonempty) (hsz : X.card ≤ 1) (t : ℕ) :
    Built c m S hw (.leaf (X.min' hx)) a src dst X.card next (growTime d S.k X.card t) := by
  obtain ⟨s,hs,hk,ht,_,hn⟩ := open_run h
  obtain ⟨v,hv,hg,hp,he⟩ := leaf_run ht h.zone hn hx hw
  have hl : large.eval s = 0 := by by_contra ne; have := (large_iff ht).mp ne; omega
  have hz : (var 22).eval s ≠ 0 := by
    rw [var_eval,ht.length]; exact word_ne hx.card_pos (by have := h.toBuilder.ids_fit X; omega)
  have run := hs.seq (Steps.no (a := expandJob) (by decide) hl (Steps.yes (b := failJob) (by decide) hz hv))
  exact ⟨_,(Progress.one run h.nonzero).weaken (le_trans (by decide : 11 ≤ 30) (grow_min ..)),
    (((hk.mono (by decide : 17 ≤ 20)).front _).writes _).trans hg le_rfl,hp,he⟩

theorem grow_run (h : Queued c m S N P X a src dst j next)
    (hw : 10*digits d S.k ≤ w) (u : S.Tape n t) (hd : Layered c S j u) (ht : Enough X.card t) :
    Built c m S hw (S.grow P t X u) a src dst X.card next (growTime d S.k X.card t) := by
  induction t generalizing m X a src dst j next with
  | zero =>
    simp [Enough] at ht
    have hx : X.card = 0 := by simp [ht]
    rw [Setup.grow,show Setup.Tree.fail X.card = Setup.Tree.fail (S := S) (n := n) 0 by rw [hx]]
    exact empty_run h hw hx _
  | succ t ih =>
    rw [Setup.grow]
    split
    · rename_i hx
      split
      · exact one_run h hw hx (by assumption) _
      · rename_i hl
        have hp := hx.card_pos
        have hsz : 2 ≤ X.card := by omega
        obtain ⟨s,hs,hk,task,hj,hn⟩ := open_run h
        have hlarge := (large_iff task).mpr hsz
        have h0 : BlockAt c S j (u 0) := by simpa only [Fin.val_zero,mul_zero,add_zero] using hd 0
        obtain ⟨v,hv,hg,ho⟩ := node_run task hx hj _ h0
        have tv := task.frame hg (by decide)
        have hvn := (hg.loc _ (by decide)).trans hn
        have frame := (((hk.mono (by decide : 17 ≤ 20)).front _).writes _).trans
          (hg.mono (by decide : 17 ≤ 25) (Zone.trial (src := src))) le_rfl
        cases eq : S.node P X (u 0) with
        | none =>
          rw [eq,Chosen] at ho
          obtain ⟨r,hr,gr,ptr,placed⟩ := fail_run tv h.zone hvn X.card hw
          have run := hs.seq (Steps.yes (b := terminal) (by decide) hlarge
            (hv.seq (Steps.no (e := var 32) (a := putFork) (by decide) ho hr)))
          refine ⟨_,(Progress.one run h.nonzero).weaken ?_,frame.trans gr le_rfl,ptr,placed⟩
          refine le_trans (by omega : _ ≤ nodeTime d S.k X.card + 30) ((node_price ..).trans ?_)
          exact Nat.mul_le_mul_right _ (by nlinarith)
        | some r =>
          rw [eq,Chosen] at ho
          have sh := Setup.node_shrinks hx eq
          have hc := Setup.children P X r
          have fits := cap_children d S.k hc (sh.strict P hx false) (sh.strict P hx true) hsz
          obtain ⟨y,hy,gy,fork⟩ := push_run tv h.zone ho ((hg.loc _ (by decide)).trans hj) hvn fits
          have fit : 3 < modulus w := by have := h.toBuilder.ids_fit X; omega
          have run := hs.seq (Steps.yes (b := terminal) (by decide) hlarge
            (hv.seq (Steps.yes (e := var 32) (b := failJob) (by decide) (chosen_tag ho fit) hy)))
          have step := (Progress.one run h.nonzero).weaken (l := nodeTime d S.k X.card + 30) (by omega)
          have wr := frame.trans gy le_rfl
          have children := combine (sub := fun b => S.grow P t (S.child P X r b) (fun i => u i.succ))
            (h.toBuilder.subtree h.zone wr) h.zone fork fits
            (fun q => ih q _ hd.tail (sh.enough P false ht))
            (fun _ q => ih q _ hd.tail (sh.enough P true ht))
          exact (children.prepend step wr).weaken (grow_price d S.k t hsz hc)
    · rename_i hx
      exact empty_run h hw (by simpa using hx) _

end NormANN.Asm
