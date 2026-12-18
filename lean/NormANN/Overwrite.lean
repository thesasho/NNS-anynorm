import NormANN.Retry
namespace NormANN.Asm
open WordRam Exp

structure Patch (m t : Store w) (k a r : ℕ) : Prop where
  loc : ∀ j : Slot, j.val < k → t.loc j = m.loc j
  data : ∀ i, i < a ∨ a+r ≤ i → t.data i = m.data i

variable {m t : Store w} {c : Context d w}

theorem Patch.front (h : Patch m t k a r) : Front m t k a :=
  ⟨h.loc,fun i hi => h.data i (.inl hi)⟩

theorem Patch.after {f : Fin n → Word w} (h : Patch m t k a r) (hs : HoldsArray m b f)
    (hb : a+r ≤ b) : HoldsArray t b f :=
  fun i => (h.data _ (.inr (by omega))).trans (hs i)

theorem add_ptr (m : Store w) {i j : Slot} (hi : m.loc i = word w a) (hj : m.loc j = word w b) :
    (var i+var j).eval m = word w (a+b) := by rw [add_eval,var_eval,var_eval,hi,hj,word_add]

theorem read_ptr (m : Store w) {i j : Slot} (hi : m.loc i = word w a) (hj : m.loc j = word w b)
    (hb : a+b < modulus w) : (get (var i+var j)).eval m = m.data (a+b) := by
  rw [get_eval,add_ptr m hi hj,word_toNat_of_lt hb]

def overwrite (counter base : Slot) (limit value : Exp) :=
  times counter limit (write (var base+var counter) value)

theorem overwrite_run (c : Context d w) (m : Store w) (counter base : Slot) (limit value : Exp)
    (f : Fin n → Word w) (hb : base.val < counter.val)
    (hl : (limit-var counter).Small) (hv : value.Small)
    (ha : m.loc base = word w a) (lo : c.protectedWords ≤ a) (hi : a+n ≤ c.top)
    (hn : ∀ t, Patch m t counter.val a n → limit.eval t = word w n)
    (hf : ∀ (i : Fin n) (t : Store w), Patch m t counter.val a i.val →
      t.loc counter = word w i.val → value.eval t = f i) :
    ∃ t, Run c (overwrite counter base limit value) m t (duration n 1) ∧
      Patch m t counter.val a n ∧ HoldsArray t a f := by
  let I := fun i t => i ≤ n ∧ Patch m t counter.val a i ∧ Filled t a f i
  have init : I 0 (m.set counter 0) := by
    exact ⟨Nat.zero_le _,⟨(Keep.set m _ _ le_rfl).loc,fun _ _ => rfl⟩,fun _ hi => by omega⟩
  have size (i : ℕ) (t : Store w) (h : I i t) : limit.eval t = word w n :=
    hn t ⟨h.2.1.loc,fun j hj => h.2.1.data j (by have := h.1; omega)⟩
  have step (i : Fin n) (t : Store w) (ht : I i.val t) (he : t.loc counter = word w i.val) :
      ∃ v, Run c (write (var base+var counter) value) t v 1 ∧ v.loc counter = word w i.val ∧
        I (i.val+1) (v.set counter (word w (i.val+1))) := by
    have h := ht.2.1
    have hr := Run.write c t (var base+var counter) value
      (by exact (by decide : (var 0+var 1).Small)) hv
      (add_ptr t ((h.loc base hb).trans ha) he) (by omega) (by omega)
    rw [hf i t h he] at hr
    refine ⟨_,hr,he,i.isLt,⟨?_,?_⟩,ht.2.2.next⟩
    · intro j hj
      rw [Store.other _ _ _ _ (show j ≠ counter by intro e; subst j; omega)]
      exact h.loc j hj
    · intro j hj
      exact (update_other t.data (a+i.val) j (f i) (by omega)).trans (h.data j (by omega))
  have fit : n < modulus w := by have := c.space; have := c.fits; omega
  obtain ⟨t,ht,_,hg,hf⟩ := Run.times c m n 1 0 counter limit _ fit hl I init size step
  rw [mul_zero] at ht
  exact ⟨t,ht,hg,fun i => hf i i.isLt⟩

def accExp := get (var 72+var 100) + get (var 71+var 100)
def clip (width b x : Exp) := nonneg width (x-b) b (nonneg width (x+b) x (-b))
theorem clip_eval (v : Store w) (width b x : Exp) :
    (clip width b x).eval v = Wide.clamp (width.eval v) (b.eval v) (x.eval v) := by
  simp only [clip,nonneg_eval,sub_eval,add_eval,neg_eval]; rfl

def projectExp := clip (var 4) (32*fac 15) (get (var 71+var 100) - get (var 73+var 100))
def applyStep := (overwrite 100 72 (var 1) accExp).seq (overwrite 100 71 (var 1) projectExp)

theorem apply_run (r : Ready c m u (b+3*d)) (h : Layout c m b)
    {x acc g : Wide.SmallVec w d} (hx : HoldsArray m b x) (ha : HoldsArray m (b+d) acc)
    (hg : HoldsArray m (b+2*d) g) :
    ∃ t, Run c applyStep m t (duration d 1+duration d 1) ∧ Front m t 100 b ∧
      HoldsArray t b (Wide.project (word w w) u x g) ∧ HoldsArray t (b+d) (acc+x) := by
  have fit := r.fit
  have lo := h.lo
  have hi := r.hi
  obtain ⟨s,hs,hk,he⟩ := overwrite_run c m 100 72 (var 1) accExp (acc+x)
    (by decide) (by decide) (by decide) h.acc (by omega) (by omega)
    (fun t ht => (ht.loc 1 (by decide)).trans r.dim) (by
      intro i t ht hv
      rw [accExp,add_eval,read_ptr t ((ht.loc 72 (by decide)).trans h.acc) hv (by omega),
        read_ptr t ((ht.loc 71 (by decide)).trans h.read) hv (by omega),
        ht.data _ (Or.inr le_rfl),ha,ht.data _ (.inl (by omega)),hx]
      rfl)
  have r' := r.frame hk.front (by decide)
  have h' := h.frame hk.front (by decide)
  have hx' := hx.frame hk.front le_rfl
  have hg' := hk.after hg (by omega)
  obtain ⟨t,ht,hf,hp⟩ := overwrite_run c s 100 71 (var 1) projectExp (Wide.project (word w w) u x g)
    (by decide) (by decide) (by decide) h'.read lo (by omega)
    (fun t ht => (ht.loc 1 (by decide)).trans r'.dim) (by
      intro i v hv hj
      have hy := r'.frame hv.front (by decide)
      have hz : (get (var 71+var 100) - get (var 73+var 100)).eval v = x i-g i := by
        rw [sub_eval,read_ptr v ((hv.loc 71 (by decide)).trans h'.read) hj (by omega),
          read_ptr v ((hv.loc 73 (by decide)).trans h'.scratch) hj (by omega),
          hv.data _ (.inr le_rfl),hx',hv.data _ (.inr (by omega)),hg']
      rw [projectExp,clip_eval,hz,mul_eval,hy.fac,var_eval,hy.width]
      rfl)
  exact ⟨_,hs.seq ht,(hk.front.mono le_rfl (Nat.le_add_right ..)).trans hf.front le_rfl le_rfl,
    hp,hf.after he le_rfl⟩

end NormANN.Asm
