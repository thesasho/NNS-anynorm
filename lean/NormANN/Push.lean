import NormANN.ForkCode
namespace NormANN.Asm
open WordRam Exp
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

structure Forked (m : Store w) (S : Setup d) (r : S.Rule n) (a right : ℕ) : Prop where
  tag : m.data a = word w (ruleTag r)
  id : m.data (a+1) = word w (ruleId r).val
  ptr : m.data (a+2) = word w right
  seed : SeedIn m S a r

variable {m t : Store w} {S : Setup d} {r : S.Rule n} {c : Context d w}
  {N : John d} {P : Fin n → Tuple d} {X : Group n}

theorem SeedIn.frame (h : SeedIn m S a r)
    (g : ∀ i, a+3 ≤ i → i < a+stride d S.k → t.data i = m.data i) :
    SeedIn t S a r := by
  cases r with
  | center => trivial
  | cut z ω =>
    obtain ⟨hw,he⟩ := h
    exact ⟨hw,(read_frame _ (fun i hi hj => g i hi (by unfold stride; omega))).trans he⟩

theorem Forked.frame {right : ℕ} (h : Forked m S r a right)
    (g : ∀ i, a ≤ i → i < a+stride d S.k → t.data i = m.data i) :
    Forked t S r a right := by
  have hs : 3 ≤ stride d S.k := Nat.le_add_right _ _
  exact ⟨(g _ le_rfl (by omega)).trans h.tag,(g _ (by omega) (by omega)).trans h.id,
    (g _ (by omega) (by omega)).trans h.ptr,h.seed.frame (fun i hi => g i (by omega))⟩

structure Pushed (m : Store w) (S : Setup d) (P : Fin n → Tuple d) (X : Group n)
    (r : S.Rule n) (a src dst j next : ℕ) : Prop where
  head : m.loc 17 = word w (a+stride d S.k)
  fork : Forked m S r a (a+stride d S.k+capacity d S.k (S.child P X r false).card)
  left : Job m (a+stride d S.k) dst src (S.child P X r false).card (j+blockSpan d S.k)
    (a+stride d S.k+capacity d S.k (S.child P X r false).card)
  right : let l := (S.child P X r false).card
          Job m (a+stride d S.k+capacity d S.k l) (dst+l) (src+l) (S.child P X r true).card
            (j+blockSpan d S.k) next
  rowsL : Packed m dst (ids (S.child P X r false))
  rowsR : Packed m (dst+(S.child P X r false).card) (ids (S.child P X r true))

theorem push_run (h : Task c m S N P X a src dst) (zone : Zone n d S.k a src dst X.card)
    (sp : SplitData m S P X a dst r) (hj : m.loc 23 = word w j) (hn : m.loc 24 = word w next)
    (fit : stride d S.k + capacity d S.k (S.child P X r false).card +
      capacity d S.k (S.child P X r true).card ≤ capacity d S.k X.card) :
    ∃ t, Steps c putFork m t 14 ∧ Writes m t 17 (arena n d S.k) (footprint d S.k a src dst X.card) ∧
      Pushed t S P X r a src dst j next := by
  let l := (S.child P X r false).card
  let k := (S.child P X r true).card
  let y := a+stride d S.k
  let z := y+capacity d S.k l
  let q := j+blockSpan d S.k
  have h5 := stride_min d S.k h.valid.hd
  have ha : a+3 ≤ y := by unfold y; omega
  have hb : y+5 ≤ z := by have := cap_ge d S.k l; unfold z; omega
  have hc : z+5 ≤ a+capacity d S.k X.card := by
    have := cap_ge d S.k k
    change stride d S.k+capacity d S.k l+capacity d S.k k ≤ _ at fit
    unfold z y; omega
  have hf := zone.endAt
  have htop := h.toBuilder.top
  have hres := h.reserve
  have ho := h.openData
  obtain ⟨hy,hz,hp,hl,hr⟩ := fork_values h sp hj hn
  obtain ⟨s,h1,hs⟩ := fields_run c m m (var 17) parentFields (by decide) rfl h.root hp
    (by omega) (by change a+3 ≤ c.top; omega)
  obtain ⟨t,h2,ht⟩ := fields_run c m s leftExp leftFields (by decide) hs.loc hy hl
    (by omega) (by change y+5 ≤ c.top; omega)
  obtain ⟨u,h3,hu⟩ := fields_run c m t rightExp rightFields (by decide) (ht.loc.trans hs.loc) hz hr
    (by omega) (by change z+5 ≤ c.top; omega)
  have hloc := hu.loc.trans (ht.loc.trans hs.loc)
  have h4 := Run.set c u 17 leftExp (word w y) (by decide)
    ((pure_of_clean (x := leftExp) (by decide) m u hloc).trans hy)
  have run := h1.seq (h2.seq (h3.seq h4.steps))
  have ha' : a ≤ y := by omega
  have w1 := hs.writes 17 (arena n d S.k) (footprint d S.k a src dst X.card)
    (by intro i hi hi'; change i < a+3 at hi'; exact .inl ⟨hi,by omega⟩)
  have w2 := ht.writes 17 (arena n d S.k) (footprint d S.k a src dst X.card)
    (by intro i hi hi'; change y ≤ i at hi; change i < y+5 at hi'; exact .inl ⟨by omega,by omega⟩)
  have w3 := hu.writes 17 (arena n d S.k) (footprint d S.k a src dst X.card)
    (by intro i hi hi'; change z ≤ i at hi; change i < z+5 at hi'; exact .inl ⟨by omega,by omega⟩)
  have hg (i : ℕ) (hi : i < y) : u.data i = s.data i :=
    (hu.keep i (.inl (show i < z by omega))).trans (ht.keep i (.inl hi))
  have rows (i : ℕ) (hi : dst ≤ i) : u.data i = m.data i := by
    have := h.seg.low'
    exact (hu.keep i (.inr (show z+5 ≤ i by omega))).trans
      ((ht.keep i (.inr (show y+5 ≤ i by omega))).trans (hs.keep i (.inr (show a+3 ≤ i by omega))))
  refine ⟨_,run,((w1.trans w2 le_rfl).trans w3 le_rfl).save 17 _ le_rfl,
    Store.here ..,⟨?_,?_,?_,?_⟩,?_,hu.job.frame (fun _ _ _ => rfl),sp.packedL.frame (fun i hi _ => rows i hi),
    sp.packedR.frame (fun i hi _ => rows i (by omega))⟩
  · exact (hg a (by omega)).trans (hs.contents 0 (by simp [header]))
  · exact (hg (a+1) (by omega)).trans (hs.contents 1 (by simp [header]))
  · exact (hg (a+2) (by omega)).trans (hs.contents 2 (by simp [header]))
  · exact sp.seed.frame (fun i hi hj => (hg i hj).trans (hs.keep i (.inr hi)))
  · exact ht.job.frame (fun i _ hi => hu.keep i (.inl (show i < z by change i < y+5 at hi; omega)))

end NormANN.Asm
