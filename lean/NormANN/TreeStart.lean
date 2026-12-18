import NormANN.GrowCode
namespace NormANN.Asm
open WordRam Exp
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def treeRand (n d k i : ℕ) := height n * blockSpan d k * i

theorem end_of_tree (i : Fin (copies n k)) (d : ℕ) :
    root n d k i.val + treeWords n d k ≤ retained n d k := by
  have he := Nat.mul_le_mul_left (treeWords n d k) i.isLt
  rw [Nat.mul_succ] at he
  unfold retained root; omega

theorem root_zone (i : Fin (copies n k)) (hd : 0 < d) (hn : 0 < n) :
    Zone n d k (root n d k i.val) (retained n d k) (retained n d k+n) n := by
  have hl : 4*d*n ≤ root n d k i.val := Nat.le_add_right ..
  have hp : 0 < 4*d*n := by positivity
  have hm : capacity d k n ≤ treeWords n d k := Nat.mul_le_mul_left _ (by unfold quota; split <;> omega)
  refine ⟨hl,hp.trans_le hl,(Nat.add_le_add_left hm _).trans (end_of_tree i d),le_rfl,
    Nat.le_add_right ..,?_,?_,.inl le_rfl⟩ <;> unfold arena <;> omega

variable {c : Context d w} {m : Store w} {S : Setup d} {N : John d} {P : Fin n → Tuple d}

theorem tree_random (h : Builder c m S N P) (hw : 10*digits d S.k ≤ w)
    (hn : Nat.clog 2 n ≤ w) (i : Fin (copies n S.k)) :
    Layered c S (treeRand n d S.k i.val) ((S.forestCodec hw hn).get c.ρ 0 i) := by
  intro t j
  obtain ⟨bits,seed⟩ := S.forest_read hw hn (Codec.raw c.ρ) i t j
  refine ⟨?_,bits,hw,seed.symm⟩
  rw [h.random]
  have hj := Nat.mul_le_mul_left (drawSpan d S.k) j.isLt
  have ht := Nat.mul_le_mul_left (blockSpan d S.k) t.isLt
  have hi := Nat.mul_le_mul_left (height n * blockSpan d S.k) i.isLt
  rw [Nat.mul_succ, mul_comm (drawSpan d S.k) (trialCap S.k)] at hj
  rw [Nat.mul_succ, mul_comm (blockSpan d S.k) (height n)] at ht
  rw [Nat.mul_succ, mul_comm (height n * blockSpan d S.k) (copies n S.k)] at hi
  change _ ≤ blockSpan d S.k at hj
  change _ ≤ randomWords n d S.k at hi
  unfold treeRand; omega

structure Starter (c : Context d w) (m : Store w) (S : Setup d) (N : John d)
    (P : Fin n → Tuple d) : Prop extends Builder c m S N P where
  dim : m.loc 1 = word w d
  copiesAt : m.loc 9 = word w (copies n S.k)
  treeSize : m.loc 12 = word w (treeWords n d S.k)

def firstIds := overwrite 18 5 (var 0) (var 18)
def setRoot := assign 17 (4*var 1*var 0 + var 12*var 16)
def initialFields := [var 5,var 5+var 0,var 0,var 8*(var 10*(1+var 11))*var 16,0]
def treeStart := firstIds.seq (setRoot.seq (depositHere initialFields))

theorem first_ids_run (h : Builder c m S N P) :
    ∃ t, Steps c firstIds m t (duration n 1) ∧ Patch m t 18 (retained n d S.k) n ∧
      Packed t (retained n d S.k) (ids (Finset.univ : Group n)) := by
  obtain ⟨t,hr,hp,hv⟩ := overwrite_run c m 18 5 (var 0) (var 18)
    (fun i : Fin n => word w i.val) (by decide) (by decide) (by decide)
    h.keep (by rw [h.openData]; omega) (by have := h.top; unfold arena at this; omega)
    (fun _ g => (g.loc _ (by decide)).trans h.count) (fun _ _ _ e => e)
  refine ⟨_,hr.steps,hp,?_⟩
  rw [ids_univ]
  intro i hi
  rw [List.getElem_finRange]
  exact hv ⟨i,by simpa using hi⟩

theorem tree_start (h : Starter c m S N P) (hn : 0 < n) (i : Fin (copies n S.k))
    (hi : m.loc 16 = word w i.val) :
    let a := root n d S.k i.val
    let b := retained n d S.k
    ∃ t, Steps c treeStart m t (duration n 1+(1+5)) ∧
      Writes m t 17 (arena n d S.k) (footprint d S.k a b (b+n) n) ∧
      Queued c t S N P Finset.univ a b (b+n) (treeRand n d S.k i.val) 0 := by
  let a := root n d S.k i.val
  let b := retained n d S.k
  let j := treeRand n d S.k i.val
  let A := footprint d S.k a b (b+n) n
  have hz : Zone n d S.k a b (b+n) n := root_zone i h.valid.hd hn
  have hs : a+5 ≤ b := (Nat.add_le_add_left (stride_min _ _ h.valid.hd) _).trans hz.upper
  obtain ⟨s,hs',hp,hp'⟩ := first_ids_run h.toBuilder
  have ha := Run.set c s 17 (4*var 1*var 0 + var 12*var 16) (word w a) (by decide) (by
    rw [add_eval,mul_eval,mul_eval,nat_eval,var_eval,var_eval,mul_eval,var_eval,var_eval,
      hp.loc _ (by decide),h.dim,hp.loc _ (by decide),h.count,hp.loc _ (by decide),h.treeSize,
      hp.loc _ (by decide),hi,word_mul,word_mul,word_mul,word_add]; rfl)
  let v := s.set 17 (word w a)
  have hv : Writes m v 17 (arena n d S.k) A :=
    ((hp.writes _).mono (by decide) (fun _ g => Or.inr (Or.inl g))).save 17 _ (by decide)
  have fields : initialFields.map (Exp.eval v) = job w b (b+n) n j 0 := by
    simp only [initialFields,List.map_cons,List.map_nil,add_eval,mul_eval,var_eval,nat_eval,
      hv.loc 5 (by decide),hv.loc 0 (by decide),hv.loc 8 (by decide),hv.loc 10 (by decide),
      hv.loc 11 (by decide),hv.loc 16 (by decide),h.keep,h.count,h.levelsN,h.trials,h.size,hi,word_add,word_mul]
    rfl
  obtain ⟨t,ht,hg⟩ := fields_run c v v (var 17) initialFields (by decide) rfl
    (a := a) (Store.here ..) fields (by rw [h.openData]; omega)
    (by change a+5 ≤ _; exact hs.trans (h.reserve.trans h.toBuilder.top))
  have ge : a+5 ≤ a+capacity d S.k n :=
    Nat.add_le_add_left ((stride_min _ _ h.valid.hd).trans (cap_ge ..)) _
  have wr := hv.trans (hg.writes 17 _ A (fun x hx hy => Or.inl ⟨hx,by change x < a+5 at hy; omega⟩)) le_rfl
  have hc : (Finset.univ : Group n).card = n := by simp
  refine ⟨_,hs'.seq (ha.steps.seq ht),wr,h.toBuilder.subtree hz wr,by rw [hc]; exact hz,
    by rw [hc]; exact hg.job,hp'.frame ?_,(congrFun hg.loc _).trans (Store.here ..)⟩
  intro x hx _
  exact hg.keep x (.inr (show a+5 ≤ x from hs.trans hx))

end NormANN.Asm
