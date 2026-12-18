import NormANN.Push
namespace NormANN.Asm
open WordRam Exp
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

def large := mux .lt 1 (var 22) 1 0
def expandJob := nodeCode.seq (branch (var 32) putFork failJob)
def buildStep := openJob.seq (branch large expandJob terminal)
def buildLoop := repeatWhile (var 17) buildStep

/-- Execution up to a loop head. A continuation may process other pending jobs. -/
def Progress (c : Context d w) (m t : Store w) (k : ℕ) :=
  ∀ ⦃v n⦄, Steps c buildLoop t v n → Steps c buildLoop m v (k+n)

variable {c : Context d w} {m s t : Store w} {S : Setup d} {N : John d}
    {P : Fin n → Tuple d} {X : Group n} {r : S.Rule n}
    {hw : 10*digits d S.k ≤ w}

theorem Progress.trans (h : Progress c m s k) (g : Progress c s t l) : Progress c m t (k+l) := by
  intro v n hv; rw [add_assoc]; exact h (g hv)
theorem Progress.weaken (h : Progress c m s k) (le : k ≤ l) : Progress c m s l :=
  fun _ _ hv => (h hv).weaken (Nat.add_le_add_right le _)
theorem Progress.one (h : Steps c buildStep m s k) (hm : m.loc 17 ≠ 0) : Progress c m s (1+k) :=
  fun _ _ hv => Steps.more (e := var 17) (by decide) hm h hv

theorem Queued.nonzero (h : Queued c m S N P X a src dst j next) : m.loc 17 ≠ 0 := by
  have ht := h.zone.upper.trans h.reserve
  rw [h.head]; exact word_ne h.zone.pos (by have := h.toBuilder.end_fit; omega)

def Built (c : Context d w) (m : Store w) (S : Setup d) (hw : 10*digits d S.k ≤ w)
    (tree : S.Tree n) (a src dst sz next time : ℕ) :=
  ∃ t, Progress c m t time ∧ Closed m t S hw tree a src dst sz next

theorem Built.weaken {tree : S.Tree n} (h : Built c m S hw tree a src dst sz next time)
    (le : time ≤ time') : Built c m S hw tree a src dst sz next time' := by
  obtain ⟨t,hr,hv⟩ := h; exact ⟨t,hr.weaken le,hv⟩

theorem Built.prepend {tree : S.Tree n} (h : Built c s S hw tree a src dst sz next l)
    (hp : Progress c m s k) (hg : Writes m s 17 (arena n d S.k) (footprint d S.k a src dst sz)) :
    Built c m S hw tree a src dst sz next (k+l) := by
  obtain ⟨t,hr,hv,hn,he⟩ := h
  exact ⟨_,hp.trans hr,hg.trans hv le_rfl,hn,he⟩

theorem Builder.subtree (h : Builder c m S N P)
    (zone : Zone n d S.k a src dst sz)
    (g : Writes m t 17 (arena n d S.k) (footprint d S.k a src dst sz)) :
    Builder c t S N P := h.frame g (by decide) zone.exclude

theorem combine {sub : Bool → S.Tree n} (h : Builder c m S N P)
    (zone : Zone n d S.k a src dst X.card)
    (fork : Pushed m S P X r a src dst j next)
    (fits : stride d S.k+capacity d S.k (S.child P X r false).card+
      capacity d S.k (S.child P X r true).card ≤ capacity d S.k X.card)
    (leftRun : let L := S.child P X r false
               let y := a+stride d S.k
               let z := y+capacity d S.k L.card
               Queued c m S N P L y dst src (j+blockSpan d S.k) z →
               Built c m S hw (sub false) y dst src L.card z t0)
    (rightRun : let l := (S.child P X r false).card
                let R := S.child P X r true
                let z := a+stride d S.k+capacity d S.k l
                ∀ s, Queued c s S N P R z (dst+l) (src+l) (j+blockSpan d S.k) next →
                Built c s S hw (sub true) z (dst+l) (src+l) R.card next t1) :
    Built c m S hw (.fork X.card r sub) a src dst X.card next (t0+t1) := by
  let L := S.child P X r false
  let R := S.child P X r true
  let y := a+stride d S.k
  let z := y+capacity d S.k L.card
  have hs : L.card+R.card ≤ X.card := Setup.children ..
  change stride d S.k+capacity d S.k L.card + capacity d S.k R.card ≤ _ at fits
  have zl : Zone n d S.k y dst src L.card := zone.left (by omega) (by omega)
  have zr : Zone n d S.k z (dst+L.card) (src+L.card) R.card := zone.right hs fits
  have he : z+capacity d S.k R.card ≤ a+capacity d S.k X.card := by unfold z y; omega
  have h5 := stride_min d S.k h.valid.hd
  have hc := cap_ge d S.k R.card
  have hend := zone.endAt
  have hbound := h.reserve
  have sep := zone.seg.sep
  have hdst := zone.seg.low'
  have hsrc := zone.seg.low
  obtain ⟨s,h0,g0,ptr0,pl⟩ := leftRun ⟨h,zl,fork.left,fork.rowsL,fork.head⟩
  change Writes m s 17 _ (footprint d S.k y dst src L.card) at g0
  have hz : y+capacity d S.k L.card = z := rfl
  have keep (i : ℕ) (hi : z ≤ i) (hj : i < z+capacity d S.k R.card) : s.data i = m.data i :=
    g0.data _ (by omega) (by unfold footprint span; omega)
  have row : Packed s (dst+L.card) (ids R) := by
    apply fork.rowsR.frame
    intro i hi hj
    rw [ids_length] at hj
    have hd := zone.seg.end2
    change dst+L.card ≤ i at hi
    change i < dst+L.card+R.card at hj
    exact g0.data _ (by omega) (by unfold footprint span; omega)
  obtain ⟨t,h1,g1,ptr1,pr⟩ := rightRun s ⟨h.subtree zl g0,zr,
    fork.right.frame (fun i hi hj => keep _ hi (by change i < z+5 at hj; omega)),row,ptr0⟩
  change Writes s t 17 _ (footprint d S.k z (dst+L.card) (src+L.card) R.card) at g1
  have gg : Writes m t 17 (arena n d S.k) (footprint d S.k a src dst X.card) := by
    have hay : a ≤ y := Nat.le_add_right ..
    exact (g0.mono le_rfl (by unfold footprint span; intros; omega)).trans
      (g1.mono le_rfl (by unfold footprint span; intros; omega)) le_rfl
  have pre (i : ℕ) (hi : i < z) : t.data i = s.data i :=
    g1.data _ (by omega) (by unfold footprint span; omega)
  have head : Forked t S r a z := by
    apply fork.fork.frame
    intro i _ hi
    change i < y at hi
    rw [pre _ (by omega)]; exact g0.data _ (by omega) (by unfold footprint span; omega)
  refine ⟨t,h0.trans h1,gg,ptr1,?_⟩
  have hy : a+stride d S.k = y := rfl
  have hay : a ≤ y := Nat.le_add_right ..
  have pl' := pl.frame (l' := a+capacity d S.k X.card) (out := t.data)
    (show z ≤ _ by omega) (fun i _ hi => pre i hi)
  cases r with
  | center i => exact .center zone.pos (by omega) head.tag head.id pl'
  | cut i ω =>
    obtain ⟨hw',seed⟩ := head.seed
    exact .cut zone.pos (by omega) head.tag head.id head.ptr seed (by omega) pl'
      (pr.frame he (fun _ _ _ => rfl))

end NormANN.Asm
