import NormANN.Zone
namespace NormANN.Asm
open WordRam Exp
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

structure Queued (c : Context d w) (m : Store w) (S : Setup d) (N : John d) (P : Fin n → Tuple d)
    (X : Group n) (a src dst rand next : ℕ) : Prop extends Builder c m S N P where
  zone : Zone n d S.k a src dst X.card
  job : Job m a src dst X.card rand next
  idsAt : Packed m src (ids X)
  head : m.loc 17 = word w a

def openJob := five 20 (fun i => get (var 17+lit i.val))

variable {m t : Store w} {c : Context d w} {S : Setup d} {N : John d} {P : Fin n → Tuple d}
    {X : Group n} {a src dst j next : ℕ}

theorem open_run (h : Queued c m S N P X a src dst j next) :
    ∃ t, Steps c openJob m t 5 ∧ Keep m t 20 ∧ Task c t S N P X a src dst ∧
      t.loc 23 = word w j ∧ t.loc 24 = word w next := by
  let vals : Wide.Digits w := ![word w src,word w dst,word w X.card,word w j,word w next]
  let get5 := fun i : Fin 5 => get (var 17+lit i.val)
  have hh := h.zone.upper.trans h.reserve
  have hs := stride_min d S.k h.valid.hd
  have he (t : Store w) (ht : Keep m t 20) : read5 get5 t = vals := by
    funext i
    change (get (var 17+lit i.val)).eval t = vals i
    rw [get_eval,add_eval,var_eval,ht.loc _ (by decide),h.head,lit_eval,word_add,
      word_toNat_of_lt (by have := h.toBuilder.end_fit; omega),ht.data]
    fin_cases i
    · exact h.job.first
    · exact h.job.second
    · exact h.job.size
    · exact h.job.tape
    · exact h.job.link
  obtain ⟨t,hr,hg,hv⟩ := five_run c m 20 get5 vals (by decide)
    (by intro i; exact (by decide : (get (var 17+lit 0)).Small)) he
  have hb := h.toBuilder.front (hg.front _) (by decide)
  exact ⟨_,hr.steps,hg,⟨hb,h.zone.lo,h.zone.upper,h.zone.seg,
    h.idsAt.frame (fun _ _ _ => congrFun hg.data _),(hg.loc _ (by decide)).trans h.head,
    congrFun hv 0,congrFun hv 1,congrFun hv 2⟩,congrFun hv 3,congrFun hv 4⟩

def depositHere (xs : List Exp) := deposit (var 17) 0 xs
def takeLink := assign 17 (var 24)
def failJob := (write (var 17) 0).seq takeLink
def leafJob := (write (var 17) 1).seq ((write (var 17+1) (get (var 20))).seq takeLink)
def terminal := branch (var 22) leafJob failJob

def Closed (m t : Store w) (S : Setup d) (hw : 10*digits d S.k ≤ w)
    (tree : S.Tree n) (a src dst sz next : ℕ) :=
  Writes m t 17 (arena n d S.k) (footprint d S.k a src dst sz) ∧ t.loc 17 = word w next ∧
    Placed t.data S hw (a+capacity d S.k sz) n a tree

variable {hw : 10*digits d S.k ≤ w}

theorem fail_run (h : Task c m S N P X a src dst) (zone : Zone n d S.k a src dst X.card)
    (hn : m.loc 24 = word w next) (k : ℕ) (hw : 10*digits d S.k ≤ w) :
    ∃ t, Steps c failJob m t 2 ∧ Closed m t S hw (.fail (n := n) k) a src dst X.card next := by
  have hh := h.upper.trans h.reserve
  have hs := stride_min d S.k h.valid.hd
  have ha : a < a+capacity d S.k X.card := by have := cap_ge d S.k X.card; omega
  have h1 := Run.write c m (var 17) 0 (by decide) (by decide) (i := a) h.root
    (by rw [h.openData]; omega) (by have := h.toBuilder.top; omega)
  have h2 := Run.set c (m.put a 0) 17 (var 24) (word w next) (by decide) hn
  have run := h1.seq h2
  have hg := (Front.refl m 17 (arena n d S.k)).writes (footprint d S.k a src dst X.card)
  exact ⟨_,run.steps,(hg.put a _ (Or.inl ⟨le_rfl,ha⟩)).save 17 _ (by decide),
    Store.here ..,.fail zone.pos ha (update_same ..)⟩

theorem leaf_run (h : Task c m S N P X a src dst) (zone : Zone n d S.k a src dst X.card)
    (hn : m.loc 24 = word w next) (hx : X.Nonempty) (hw : 10*digits d S.k ≤ w) :
    ∃ t, Steps c leafJob m t 3 ∧ Closed m t S hw (.leaf (X.min' hx)) a src dst X.card next := by
  have hh := h.upper.trans h.reserve
  have hs := stride_min d S.k h.valid.hd
  have ha : a+1 < a+capacity d S.k X.card := by have := cap_ge d S.k X.card; omega
  have h1 := Run.write c m (var 17) 1 (by decide) (by decide) (i := a) h.root
    (by rw [h.openData]; omega) (by have := h.toBuilder.top; omega)
  let s := m.put a (word w 1)
  let id := word w (X.min' hx).val
  have h2 := Run.write c s (var 17+1) (get (var 20)) (by decide) (by decide) (i := a+1)
    (by rw [add_eval,var_eval,show s.loc 17 = _ from h.root,nat_eval,word_add])
    (by rw [h.openData]; omega) (by have := h.toBuilder.top; omega)
  have he : (get (var 20)).eval s = id := by
    have hu := h.seg.end1; have := h.toBuilder.end_fit
    rw [get_eval,var_eval,show s.loc 20 = _ from h.first,word_toNat_of_lt (by omega)]
    have he : src ≠ a := by have := h.seg.low; have := h.upper; omega
    exact (update_other m.data a src _ he).trans (h.idsAt.min hx)
  rw [he] at h2
  have h3 := Run.set c (s.put (a+1) id) 17 (var 24) (word w next) (by decide) hn
  have run := h1.seq (h2.seq h3)
  have hg := (Front.refl m 17 (arena n d S.k)).writes (footprint d S.k a src dst X.card)
  refine ⟨_,run.steps,((hg.put a _ (.inl ⟨le_rfl,by omega⟩)).put (a+1) _
    (.inl ⟨by omega,ha⟩)).save 17 _ (by decide),Store.here ..,.leaf zone.pos ha ?_ (update_same ..)⟩
  exact (update_other s.data (a+1) a id (by omega)).trans (update_same ..)

end NormANN.Asm
