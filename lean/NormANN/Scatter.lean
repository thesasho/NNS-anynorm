import NormANN.Rows
namespace NormANN.Asm
open WordRam Exp
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

def emitId := (write (var 44) (get (var 45))).seq (assign 44 (var 44+1))
def scanNext := (assign 45 (var 45+1)).seq (assign 46 (var 46-1))
def scatterBody (judge : Block) (test : Exp) :=
  judge.seq ((branch test emitId .empty).seq scanNext)
def scatterLoop (judge : Block) (test : Exp) := repeatWhile (var 46) (scatterBody judge test)
def scatterInit (dst : Exp) :=
  (assign 44 dst).seq ((assign 45 (var 20)).seq (assign 46 (var 22)))
def scatter (dst : Exp) (judge : Block) (test : Exp) := (scatterInit dst).seq (scatterLoop judge test)
def scatterTime (n k : ℕ) := 3+(n*(1+(k+5))+1)

variable {m s t : Store w} {c : Context d w} {xs : List (Fin n)} {i : Fin n}
    {judge : Block} {test : Exp} {f : Fin n → Bool}

def Judge (c : Context d w) (m : Store w) (b a l : ℕ) (judge : Block) (test : Exp)
    (f : Fin n → Bool) (k : ℕ) :=
  ∀ t, Writes m t 44 b (span a l) → ∀ (i : Fin n) (src : ℕ), src < b →
    t.loc 45 = word w src → t.data src = word w i.val →
    ∃ v, Steps c judge t v k ∧ Front t v 47 b ∧ (test.eval v ≠ 0 ↔ f i = true)

theorem emit_run (h : m.loc 44 = word w a) (hs : m.loc 45 = word w src)
    (hi : m.data src = word w i.val) (hf : src < modulus w)
    (lo : c.protectedWords ≤ a) (ha : a < c.top) :
    ∃ t, Steps c emitId m t 2 ∧ Writes m t 44 b (span a 1) ∧
      t.data a = word w i.val ∧ t.loc 44 = word w (a+1) ∧
      t.loc 45 = m.loc 45 ∧ t.loc 46 = m.loc 46 := by
  have hw := Run.write c m (var 44) (get (var 45)) (by decide) (by decide) h lo ha
  rw [get_eval,var_eval,hs,word_toNat_of_lt hf,hi] at hw
  let s := m.put a (word w i.val)
  have hh := Run.set c s 44 (var 44+1) (word w (a+1)) (by decide)
    (by rw [add_eval,var_eval,show s.loc 44 = _ from h,nat_eval,word_add])
  have run := hw.seq hh
  have hk : Writes m s 44 b (span a 1) :=
    ((Front.refl m 44 b).writes _).put _ _ (by unfold span; omega)
  exact ⟨_,run.steps,hk.save 44 _ (by decide),update_same ..,Store.here ..,
    Store.other s 44 45 _ (by decide),Store.other s 44 46 _ (by decide)⟩

theorem scan_next (c : Context d w) (m : Store w) (hs : m.loc 45 = word w src)
    (hn : m.loc 46 = word w (r+1)) (hf : 1 < modulus w) :
    ∃ t, Steps c scanNext m t 2 ∧ Keep m t 45 ∧ t.loc 45 = word w (src+1) ∧ t.loc 46 = word w r := by
  have h1 := Run.set c m 45 (var 45+1) (word w (src+1)) (by decide)
    (by rw [add_eval,var_eval,hs,nat_eval,word_add])
  have h2 := Run.set c (m.set 45 (word w (src+1))) 46 (var 46-1) (word w r) (by decide) (by
    rw [sub_eval,var_eval,Store.other _ 45 46 _ (by decide),hn,nat_eval,word_sub (r+1) 1 hf
      (by omega),Nat.succ_sub_one])
  have run := h1.seq h2
  exact ⟨_,run.steps,(Keep.set m 45 _ (by decide : 45 ≤ (45:Slot).val)).save 46 _ (by decide),
    (Store.other _ 46 45 _ (by decide)).trans (Store.here ..), Store.here ..⟩

theorem scatter_loop (small : test.Small)
    (h : Judge c m b a (xs.filter f).length judge test f k) (hb : b ≤ c.top)
    (srcs : Packed m src xs) (hs : src+xs.length ≤ b)
    (lo : c.protectedWords ≤ a) (ha : a+(xs.filter f).length ≤ b)
    (sep : src+xs.length ≤ a ∨ a+(xs.filter f).length ≤ src)
    (hd : m.loc 44 = word w a) (hp : m.loc 45 = word w src) (hn : m.loc 46 = word w xs.length) :
    ∃ t, Steps c (scatterLoop judge test) m t (xs.length*(1+(k+5))+1) ∧
      Writes m t 44 b (span a (xs.filter f).length) ∧
      Packed t a (xs.filter f) ∧ t.loc 44 = word w (a+(xs.filter f).length) := by
  have fit : b < modulus w := by have := c.space; have := c.fits; omega
  induction xs generalizing m a src with
  | nil =>
    have he : (var 46).eval m = 0 := hn
    simp only [List.length_nil,List.filter_nil,zero_mul,zero_add,add_zero]
    exact ⟨_,(Run.stop (by decide) he).steps,(Front.refl ..).writes _,fun i hi => by simp at hi,hd⟩
  | cons i xs ih =>
    simp only [List.length_cons] at hs hn sep ⊢
    have guard : (var 46).eval m ≠ 0 := by
      rw [var_eval,hn]; exact word_ne (by omega) (by omega)
    obtain ⟨s,hr,hk,hf⟩ := h m ((Front.refl ..).writes _) i src (by omega) hp srcs.head
    have hs44 := (hk.loc 44 (by decide)).trans hd
    have hs45 := (hk.loc 45 (by decide)).trans hp
    have hs46 := (hk.loc 46 (by decide)).trans hn
    have hsrd := (hk.data src (by omega)).trans srcs.head
    have next {z} {p : ℕ} (hz : Writes m z 44 b (span a ((i::xs).filter f).length))
        (h45 : z.loc 45 = word w src) (h46 : z.loc 46 = word w (xs.length+1))
        (h44 : z.loc 44 = word w p) (ap : a ≤ p)
        (endp : p+(xs.filter f).length = a+((i::xs).filter f).length) :
        ∃ v, Steps c scanNext z v 2 ∧ Writes m v 44 b (span a ((i::xs).filter f).length) ∧
          Keep z v 45 ∧ ∃ t, Steps c (scatterLoop judge test) v t (xs.length*(1+(k+5))+1) ∧
            Writes v t 44 b (span p (xs.filter f).length) ∧ Packed t p (xs.filter f) ∧
            t.loc 44 = word w (p+(xs.filter f).length) := by
      obtain ⟨v,hv,hg,h45',h46'⟩ := scan_next c z h45 h46 (by omega)
      have hw := hz.thenFront (hg.front b) (by decide)
      have ht := srcs.tail.frame (t := v) (fun j hj hj' =>
        hw.data _ (by omega) (by unfold span; omega))
      have h' : Judge c v b p (xs.filter f).length judge test f k := by
        intro t g
        exact h t (hw.trans (g.mono le_rfl (by unfold span; intros; omega)) le_rfl)
      exact ⟨_,hv,hw,hg,ih h' ht (by omega) (by omega) (by omega) (by omega)
        ((hg.loc _ (by decide)).trans h44) h45' h46'⟩
    cases hi : f i with
    | true =>
      have he : ((i::xs).filter f) = i::xs.filter f := by simp [hi]
      have hv : ((i::xs).filter f).length = (xs.filter f).length+1 := by rw [he]; rfl
      obtain ⟨z,hz,hg,hz0,h44,h45,h46⟩ := emit_run (b := b) hs44 hs45 hsrd (by omega) lo (by omega)
      have hw := (hk.mono (by decide : 44 ≤ 47) le_rfl).writes (span a ((i::xs).filter f).length)
      obtain ⟨v,hv',hw',hvz,t,ht,ht',htp,htd⟩ := next
        (hw.trans (hg.mono le_rfl (by unfold span; intros; omega)) le_rfl)
        (h45.trans hs45) (h46.trans hs46) h44 (by omega) (by omega)
      have hy := Steps.yes (b := .empty) small (hf.mpr hi) hz
      have run := Steps.more (by decide) guard (hr.seq (hy.seq hv')) ht
      refine ⟨_,run.weaken (by rw [Nat.succ_mul]; omega),
        hw'.trans (ht'.mono le_rfl (by unfold span; intros; omega)) le_rfl,?_,?_⟩
      · rw [he]; apply htp.cons
        rw [ht'.data _ (by omega) (by unfold span; omega),hvz.data,hz0]
      · rw [htd,show a+1+(xs.filter f).length = a+((i::xs).filter f).length by omega]
    | false =>
      have he : ((i::xs).filter f) = xs.filter f := by simp [hi]
      have hw := (hk.mono (by decide : 44 ≤ 47) le_rfl).writes (span a ((i::xs).filter f).length)
      obtain ⟨v,hv,hw',_,t,ht,ht',htp,htd⟩ := next hw hs45 hs46 hs44 le_rfl (by rw [he])
      have h0 : test.eval s = 0 := by by_contra hn; simp [hi] at hf; contradiction
      have hy := Steps.no (a := emitId) small h0 (Run.empty c s).steps
      have run := Steps.more (by decide) guard (hr.seq (hy.seq hv)) ht
      rw [he] at hw' ⊢
      exact ⟨_,run.weaken (by rw [Nat.succ_mul]; omega),hw'.trans ht' le_rfl,htp,htd⟩

theorem scatter_run {X : Group n} (small : test.Small) {dst : Exp} (sm : dst.Small)
    (h : Judge c m b a (X.filter fun i => f i).card judge test f k) (hb : b ≤ c.top)
    (srcs : Packed m src (ids X)) (hs : src+X.card ≤ b)
    (lo : c.protectedWords ≤ a) (ha : a+(X.filter fun i => f i).card ≤ b)
    (sep : src+X.card ≤ a ∨ a+(X.filter fun i => f i).card ≤ src)
    (hd : dst.eval m = word w a) (hp : m.loc 20 = word w src) (hn : m.loc 22 = word w X.card) :
    let Y := X.filter (fun i => f i)
    ∃ t, Steps c (scatter dst judge test) m t (scatterTime X.card k) ∧
      Writes m t 44 b (span a Y.card) ∧ Packed t a (ids Y) ∧ t.loc 44 = word w (a+Y.card) := by
  let s := m.set 44 (word w a)
  let t := s.set 45 (word w src)
  let u := t.set 46 (word w X.card)
  have hk : Keep m s 44 := Keep.set m 44 _ (by decide)
  have ht : Keep m t 44 := hk.save 45 _ (by decide)
  have hu : Front m u 44 b := (ht.save 46 _ (by decide)).front _
  have h1 := Run.set c m 44 dst (word w a) sm hd
  have h2 := Run.set c s 45 (var 20) _ (by decide) ((hk.loc _ (by decide)).trans hp)
  have h3 := Run.set c t 46 (var 22) _ (by decide) ((ht.loc _ (by decide)).trans hn)
  have he : Judge c u b a ((ids X).filter f).length judge test f k := by
    rw [ids_filter,ids_length]
    exact fun z g => h z ((hu.writes _).trans g le_rfl)
  have hp' : Packed u src (ids X) := srcs
  obtain ⟨v,hv,hg,hf,hend⟩ := scatter_loop small he hb hp' (by rwa [ids_length]) lo
    (by rwa [ids_filter,ids_length]) (by rwa [ids_filter,ids_length,ids_length])
    (by unfold u t s; rw [Store.other _ 46 44 _ (by decide),Store.other _ 45 44 _ (by decide),Store.here])
    (by unfold u t; rw [Store.other _ 46 45 _ (by decide),Store.here])
    (by rw [ids_length]; exact Store.here ..)
  rw [ids_filter,ids_length] at hg hend
  rw [ids_filter] at hf
  rw [ids_length] at hv
  have run := (h1.seq (h2.seq h3)).steps.seq hv
  exact ⟨_,run,(hu.writes _).trans hg le_rfl,hf,hend⟩

end NormANN.Asm
