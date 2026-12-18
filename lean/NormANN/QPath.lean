import NormANN.QBranch
namespace NormANN.Asm
open WordRam Exp
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def resultId (w : ℕ) (ans : Option (Fin n)) := word w (ans.elim 0 fun i => i.val+1)
def pathTime (d k h : ℕ) := (h+1)*(1+hopTime d k)+1

variable {m t : Store w} {c : Context d w} {S : Setup d} {N : John d}
  {P : Fin n → Tuple d} {q : Tuple d} {a : ℕ} {hw : 10*digits d S.k ≤ w}

theorem Placed.bounds {tree : S.Tree n} (h : Placed m.data S hw l n a tree) :
    0 < a ∧ a < l := by
  have hs : 3 ≤ stride d S.k := Nat.le_add_right _ _
  cases h <;> omega

theorem path_run (h : Query c m S N P q) (tree : S.Tree n)
    (placed : Placed m.data S hw (retained n d S.k) n a tree)
    (ha : m.loc 21 = word w a) (hz : m.loc 20 = 0) :
    ∃ t, Steps c path m t (pathTime d S.k tree.depth) ∧ Front m t 20 (edge S n) ∧
      t.loc 20 = resultId w (S.search P q tree) := by
  induction tree generalizing m a with
  | fail k =>
    obtain ⟨lo,hi⟩ := placed.bounds
    have guard : (var 21).eval m ≠ 0 := by
      rw [var_eval,ha]; exact word_ne lo ((hi.trans_le h.reserve).trans h.toKernel.in_range)
    cases placed with
    | fail _ _ ht =>
      have he : tag.eval m = 0 := (h.tag_read ha hi).trans ht
      have hr := Steps.no (a := prepNode.seq (branch isCut cutStep nearStep)) (by decide) he
        (Run.set c m 21 0 0 (by decide) rfl).steps
      have hs : Steps c path (m.set 21 0) (m.set 21 0) 1 :=
        (Run.stop (x := var 21) (by decide) (Store.here ..)).steps
      have run := Steps.more (by decide) guard hr hs
      refine ⟨_,run.weaken ?_,(Keep.set m 21 0 (by decide : 20 ≤ (21:Slot).val)).front _,
        (Store.other _ 21 20 _ (by decide)).trans hz⟩
      unfold pathTime hopTime; rw [Nat.succ_mul]; omega
  | leaf i =>
    obtain ⟨lo,hi⟩ := placed.bounds
    have guard : (var 21).eval m ≠ 0 := by
      rw [var_eval,ha]; exact word_ne lo ((hi.trans_le h.reserve).trans h.toKernel.in_range)
    cases placed with
    | leaf _ hab ht hid =>
      obtain ⟨t,hr,hf,hid',hc⟩ := near_run h ha hab hid (Or.inl rfl) ht
      have hstop : (var 21).eval t = 0 := by rw [var_eval,hc]; split <;> simp
      have hs : Steps c path t t 1 := (Run.stop (by decide) hstop).steps
      have run := Steps.more (by decide) guard hr hs
      refine ⟨_,run.weaken ?_,hf,?_⟩
      · unfold pathTime; rw [Nat.succ_mul]; omega
      · rw [hid',Setup.search]; split <;> rfl
  | fork k r sub ih =>
    obtain ⟨lo,hi⟩ := placed.bounds
    have guard : (var 21).eval m ≠ 0 := by
      rw [var_eval,ha]; exact word_ne lo ((hi.trans_le h.reserve).trans h.toKernel.in_range)
    have goto (b : Bool) {j : ℕ} (hp : Placed m.data S hw (retained n d S.k) n j (sub b))
        {s} (hr : Steps c hop m s (hopTime d S.k)) (hf : Front m s 20 (edge S n))
        (hc : s.loc 21 = word w j) (hs : s.loc 20 = 0) :
        ∃ t, Steps c path m t (pathTime d S.k (Setup.Tree.fork k r sub).depth) ∧
          Front m t 20 (edge S n) ∧ t.loc 20 = resultId w (S.search P q (sub b)) := by
      have ht := hp.frame le_rfl (fun i _ he => hf.data _ (he.trans_le h.reserve))
      obtain ⟨u,hu,hu',he⟩ := ih b (h.frame hf (by decide)) ht hc hs
      have run := Steps.more (by decide) guard hr hu
      refine ⟨_,run.weaken ?_,hf.trans hu' le_rfl le_rfl,he⟩
      rw [pathTime,pathTime,Setup.Tree.depth]
      have lb : (sub b).depth + 1 + 1 ≤ 1 + max (sub false).depth (sub true).depth + 1 := by
        cases b <;> omega
      have hx := Nat.mul_le_mul_right (1+hopTime d S.k) lb
      rw [Nat.succ_mul ((sub b).depth+1)] at hx
      omega
    cases r with
    | center i =>
      cases placed with
      | center _ hab ht hid hl =>
        obtain ⟨t,hr,hf,hid',hc⟩ := near_run h ha hab hid (Or.inr rfl) ht
        by_cases yes : S.answers (P i) q
        · rw [if_pos yes] at hid' hc
          have hs : Steps c path t t 1 := (Run.stop (x := var 21) (by decide) hc).steps
          have run := Steps.more (by decide) guard hr hs
          refine ⟨_,run.weaken ?_,hf,?_⟩
          · unfold pathTime; rw [Nat.succ_mul]; omega
          · rw [Setup.search,Setup.route,if_pos yes]; exact hid'
        · rw [if_neg yes] at hid' hc
          rw [if_neg (by decide : ¬(2:ℕ) = 1)] at hc
          rw [Setup.search,Setup.route,if_neg yes]
          exact goto false hl hr hf hc hid'
    | cut i ω =>
      cases placed with
      | cut _ hab ht hid ptr seed _ hl hh =>
        obtain ⟨t,hr,hf,hz',hc⟩ := cut_run h ha hz hab hid ht ptr seed
        rw [Setup.search,Setup.route]
        cases eq : S.paint (P i) ω q with
        | true => rw [if_pos eq] at hc; exact goto true hh hr hf hc hz'
        | false => rw [if_neg (by simp [eq])] at hc; exact goto false hl hr hf hc hz'

end NormANN.Asm
