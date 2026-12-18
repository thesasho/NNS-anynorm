import NormANN.TreeStart
namespace NormANN.Asm
open WordRam Exp
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace Steps
variable {c : Context d w} {m : Store w} {b : Block} {x : Exp}

theorem loop (I : ℕ → Store w → Prop) (n : ℕ) (hx : x.Small) (hi : I 0 m)
    (body : ∀ j < n, ∀ s, I j s → x.eval s ≠ 0 ∧ ∃ t, Steps c b s t k ∧ I (j+1) t)
    (done : ∀ s, I n s → x.eval s = 0) :
    ∃ t, Steps c (repeatWhile x b) m t (n*(1+k)+1) ∧ I n t := by
  suffices ∀ a l, a+l=n → ∀ s, I a s →
      ∃ t, Steps c (repeatWhile x b) s t (l*(1+k)+1) ∧ I n t from this 0 n (by omega) m hi
  intro a l
  induction l generalizing a with
  | zero =>
    intro h s hs
    simp only [add_zero] at h
    subst a
    simp only [zero_mul,zero_add]
    exact ⟨s,(Run.stop hx (done s hs)).steps,hs⟩
  | succ l ih =>
    intro h s hs
    obtain ⟨he,t,ht,hz⟩ := body a (by omega) s hs
    obtain ⟨u,hu,hv⟩ := ih (a+1) (by omega) t hz
    rw [Nat.succ_mul l]
    exact ⟨u,(more hx he ht hu).weaken (by omega),hv⟩

theorem times (c : Context d w) (m : Store w) (n k : ℕ)
    (j : Slot) (limit : Exp) (body : Block)
    (hn : n < modulus w) (hl : (limit-var j).Small)
    (I : ℕ → Store w → Prop) (init : I 0 (m.set j 0))
    (size : ∀ i s, I i s → limit.eval s = word w n)
    (step : ∀ i : Fin n, ∀ s, I i.val s → s.loc j = word w i.val →
      ∃ t, Steps c body s t k ∧ t.loc j = word w i.val ∧ I (i.val+1) (t.set j (word w (i.val+1)))) :
    ∃ t, Steps c (Asm.times j limit body) m t (duration n k) ∧ I n t := by
  let J := fun i s => I i s ∧ s.loc j = word w i
  have hj : J 0 (m.set j 0) := ⟨init,Store.here ..⟩
  have hguard (i : ℕ) (s : Store w) (h : J i s) (hi : i ≤ n) :
      (limit-var j).eval s = word w (n-i) := by
    rw [sub_eval,size i s h.1,var_eval,h.2,word_sub _ _ (by omega) hi]
  have hbody (i : ℕ) (hi : i < n) (s : Store w) (h : J i s) :
      (limit-var j).eval s ≠ 0 ∧ ∃ t,
        Steps c (body.seq (Asm.assign j (var j+1))) s t (k+1) ∧ J (i+1) t := by
    refine ⟨by rw [hguard i s h hi.le]; exact word_ne (by omega) (by omega),?_⟩
    obtain ⟨t,ht,he,hu⟩ := step ⟨i,hi⟩ s h.1 h.2
    have ha := Run.set c t j (var j+1) (word w (i+1))
      (by exact (by decide : (var 0 + 1).Small))
      (by rw [add_eval,var_eval,he,nat_eval,word_add])
    exact ⟨_,ht.seq ha.steps,hu,Store.here ..⟩
  obtain ⟨t,ht,he,_⟩ := Steps.loop J n hl hj hbody (fun s hs => by rw [hguard n s hs le_rfl, Nat.sub_self]; rfl)
  have h0 := Run.set c m j 0 0 (by decide) rfl
  have hr := h0.steps.seq ht
  exact ⟨t,hr,he⟩

end Steps

def treeBody := treeStart.seq buildLoop
def treeTime (n d k : ℕ) := duration n 1+(1+5)+(growTime d k n (height n)+1)
def forestCode := times 16 (var 9) treeBody

variable {c : Context d w} {m : Store w} {S : Setup d} {N : John d} {P : Fin n → Tuple d}

theorem Starter.save (h : Starter c m S N P) (v : Word w) :
    Starter c (m.set 16 v) S N P := by
  have g := Keep.set m 16 v (by decide : 15 ≤ (16:Slot).val)
  exact ⟨h.toBuilder.front (g.front _) le_rfl,(g.loc _ (by decide)).trans h.dim,
    (g.loc _ (by decide)).trans h.copiesAt,(g.loc _ (by decide)).trans h.treeSize⟩

theorem tree_body (h : Starter c m S N P) (hn : 0 < n) (hw : 10*digits d S.k ≤ w)
    (hl : Nat.clog 2 n ≤ w) (i : Fin (copies n S.k)) (hi : m.loc 16 = word w i.val) :
    let idx := S.build P ((S.forestCodec hw hl).get c.ρ 0)
    let a := root n d S.k i.val
    ∃ t, Steps c treeBody m t (treeTime n d S.k) ∧ Starter c t S N P ∧ Front m t 17 a ∧
      Placed t.data S hw (a+treeWords n d S.k) n a (idx i) := by
  have hc : (Finset.univ : Group n).card = n := by simp
  obtain ⟨s,hs,hg,hq⟩ := tree_start h hn i hi
  obtain ⟨t,step,wr,endAt,ht⟩ := grow_run hq hw _ (tree_random h.toBuilder hw hl i)
    (by rw [hc]; exact enough n)
  rw [hc] at step wr ht
  have hz : (var 17).eval t = 0 := endAt
  have run := hs.seq (step (Run.stop (by decide) hz).steps)
  have zone := root_zone i h.valid.hd hn
  have hh := hg.trans wr le_rfl
  have hb : Starter c t S N P := ⟨h.toBuilder.subtree zone hh,(hh.loc _ (by decide)).trans h.dim,
    (hh.loc _ (by decide)).trans h.copiesAt,(hh.loc _ (by decide)).trans h.treeSize⟩
  have ha : root n d S.k i.val ≤ retained n d S.k := (Nat.le_add_right ..).trans zone.upper
  have hm : capacity d S.k n ≤ treeWords n d S.k :=
    Nat.mul_le_mul_left _ (by unfold quota; split <;> omega)
  exact ⟨_,run,hb,hh.front (ha.trans h.reserve) (by unfold footprint span; intros; omega),
    ht.frame (Nat.add_le_add_left hm _) (fun _ _ _ => rfl)⟩

theorem forest_run (h : Starter c m S N P) (hn : 0 < n) (hw : 10*digits d S.k ≤ w)
    (hl : Nat.clog 2 n ≤ w) (hf : copies n S.k < modulus w) :
    ∃ t, Steps c forestCode m t (duration (copies n S.k) (treeTime n d S.k)) ∧
      t.loc 5 = word w (retained n d S.k) ∧
      Indexed t.data S hw P (S.build P ((S.forestCodec hw hl).get c.ρ 0)) := by
  let idx := S.build P ((S.forestCodec hw hl).get c.ρ 0)
  let I := fun j t => Starter c t S N P ∧ ∀ i : Fin (copies n S.k), i.val < j →
    Placed t.data S hw (root n d S.k i.val+treeWords n d S.k) n (root n d S.k i.val) (idx i)
  have init : I 0 (m.set 16 0) := ⟨h.save _,fun _ hi => by omega⟩
  have body (i : Fin (copies n S.k)) (s : Store w) (hs : I i.val s) (hi : s.loc 16 = word w i.val) :
      ∃ t, Steps c treeBody s t (treeTime n d S.k) ∧ t.loc 16 = word w i.val ∧
        I (i.val+1) (t.set 16 (word w (i.val+1))) := by
    obtain ⟨t,hr,ht,hg,he⟩ := tree_body hs.1 hn hw hl i hi
    refine ⟨_,hr,(hg.loc _ (by decide)).trans hi,ht.save _,?_⟩
    intro j hj
    by_cases e : j = i
    · subst j; exact he
    have hji : j.val < i.val := by omega
    have bound : root n d S.k j.val + treeWords n d S.k ≤ root n d S.k i.val := by
      have hx := Nat.mul_le_mul_left (treeWords n d S.k) hji
      rw [Nat.mul_succ] at hx; unfold root; omega
    exact (hs.2 j hji).frame le_rfl (fun x _ hx => hg.data x (hx.trans_le bound))
  obtain ⟨t,hr,ht,he⟩ := Steps.times c m _ _ 16 (var 9) treeBody hf (by decide) I init
    (fun _ _ hs => hs.1.copiesAt) body
  exact ⟨_,hr,ht.keep,fun i => ht.data i,fun i =>
    (he i i.isLt).frame (end_of_tree i d) (fun _ _ _ => rfl)⟩

end NormANN.Asm
