import NormANN.Scan
namespace NormANN.Asm
open WordRam Exp
set_option maxRecDepth 4096

structure Front (m t : Store w) (n p : ℕ) : Prop where
  loc : ∀ j : Slot, j.val < n → t.loc j = m.loc j
  data : ∀ i, i < p → t.data i = m.data i

variable {s m t v : Store w} {c : Context d w}

theorem Keep.front (h : Keep m t k) (p : ℕ) : Front m t k p :=
  ⟨h.loc,fun _ _ => by rw [h.data]⟩

namespace Front

theorem refl (m : Store w) (n p : ℕ) : Front m m n p := (Keep.refl m n).front p
theorem trans (h : Front m t n p) (g : Front t v k q) (hn : n ≤ k) (hp : p ≤ q) :
    Front m v n p := ⟨fun i hi => (g.loc i (by omega)).trans (h.loc i hi),
      fun i hi => (g.data i (by omega)).trans (h.data i hi)⟩
theorem mono (h : Front m t k q) (hn : n ≤ k) (hp : p ≤ q) :
    Front m t n p := ⟨fun i hi => h.loc i (by omega),fun i hi => h.data i (by omega)⟩
theorem save (h : Front m t n p) (j : Slot) (x : Word w) (hj : n ≤ j.val) :
    Front m (t.set j x) n p := h.trans ((Keep.set t j x hj).front p) le_rfl le_rfl
theorem put (h : Front m t n p) (j : ℕ) (x : Word w) (hj : p ≤ j) :
    Front m (t.put j x) n p :=
  ⟨h.loc,fun i hi => (update_other t.data j i x (by omega)).trans (h.data i hi)⟩
theorem keep (h : Front m s n p) (g : Keep s t k) (hk : n ≤ k) : Front m t n p :=
  h.trans (g.front p) hk le_rfl
theorem bank (h : Front m t n p) (hk : k+5 ≤ n) (hn : n ≤ 256) :
    read5 (Asm.bank k) t = read5 (Asm.bank k) m :=
  funext fun i => h.loc (slot k i) (by rw [slot_val (by omega)]; omega)

end Front

structure Ready (c : Context d w) (m : Store w) (u p : ℕ) : Prop where
  width : m.loc 4 = word w w
  dim : m.loc 1 = word w d
  scale : m.loc 7 = word w u
  base : m.loc 14 = word w p
  prec : c.b = 32*u
  count : 32*u+2 < modulus w
  lo : c.protectedWords ≤ p
  hi : p+d ≤ c.top
  pos : 0 < w

theorem Ready.fit (h : Ready c m u p) : p+d < modulus w := by
  have := c.space; have := c.fits; have := h.hi; omega
theorem Ready.dfit (h : Ready c m u p) : d < modulus w := by have := h.fit; omega

theorem Ready.frame (h : Ready c m u p) (ht : Front m t n q) (hn : 15 ≤ n) :
    Ready c t u p :=
  ⟨(ht.loc 4 (by change 4 < n; omega)).trans h.width,
   (ht.loc 1 (by change 1 < n; omega)).trans h.dim,
   (ht.loc 7 (by change 7 < n; omega)).trans h.scale,
   (ht.loc 14 (by change 14 < n; omega)).trans h.base,h.prec,h.count,h.lo,h.hi,h.pos⟩

def HoldsArray (m : Store w) (p : ℕ) (f : Fin d → Word w) :=
  ∀ i, m.data (p+i.val) = f i

theorem HoldsArray.frame {f : Fin d → Word w} (h : HoldsArray m p f)
    (ht : Front m t n q) (hp : p+d ≤ q) : HoldsArray t p f :=
  fun i => (ht.data _ (by omega)).trans (h i)

def Filled (m : Store w) (p : ℕ) (f : Fin d → Word w) (k : ℕ) :=
  ∀ i : Fin d, i.val < k → m.data (p+i.val) = f i

theorem Filled.next {f : Fin d → Word w} {i : Fin d} (h : Filled m p f i.val) :
    Filled (m.put (p+i.val) (f i)) p f (i.val+1) := by
  intro j hj
  by_cases he : j = i
  · subst j; exact update_same ..
  · exact (update_other m.data (p+i.val) (p+j.val) (f i) (by omega)).trans (h j (by omega))

def bufferBody (a b : Five) :=
  (divide a b).seq (write (var 14 + var 230) (var 240))
def bufCall (a b : Five) :=
  (times 230 (var 1) (bufferBody a b)).seq (call 229 (var 14))
def divTime (u : ℕ) := 3+((32*u+2)*4+1)
def bufTime (d u : ℕ) := duration d (divTime u+1)+1

theorem buffer_run (h : Ready c m u p) {a b : Five} (hc : (nextLow a b).Small)
    (x y : Fin d → Wide.Digits w)
    (hr : ∀ (i : Fin d) (t : Store w), Front m t 230 p → t.loc 230 = word w i.val →
      read5 a t = x i ∧ read5 b t = y i)
    (ok : Wide.ValidCall c.a c.b (fun i => Wide.quotient (word w w) (x i) (y i) (32*u))) :
    ∃ t, Run c (bufCall a b) m t (bufTime d u) 1 ∧ Front m t 229 p ∧
      t.loc 229 = Wide.port c.a (fun i => Wide.quotient (word w w) (x i) (y i) (32*u)) := by
  let f := fun i => Wide.quotient (word w w) (x i) (y i) (32*u)
  let I := fun i s => Front m s 230 p ∧ Filled s p f i
  have init : I 0 (m.set 230 0) :=
    ⟨(Keep.set m 230 _ (by decide : 230 ≤ (230:Slot).val)).front p,fun _ hi => by omega⟩
  have step (i : Fin d) (s : Store w) (hs : I i.val s) (he : s.loc 230 = word w i.val) :
      ∃ t, Run c (bufferBody a b) s t (divTime u+1) ∧
        t.loc 230 = word w i.val ∧ I (i.val+1) (t.set 230 (word w (i.val+1))) := by
    have h' := h.frame hs.1 (by decide)
    obtain ⟨z,hz,hk,hv⟩ := divide_run c hc h'.width h'.scale h.count
      (fun t ht => hr i t (hs.1.keep ht (by decide)) ((ht.loc _ (by decide)).trans he))
    have he' := (hk.loc _ (by decide)).trans he
    have hw := Run.write c z (var 14 + var 230) (var 240) (by decide) (by decide)
      (i := p+i.val) (by rw [add_eval,var_eval,hk.loc _ (by decide),h'.base,var_eval,he',word_add])
      (by have := h.lo; omega) (by have := h.hi; omega)
    rw [var_eval,hv] at hw
    have hz' : Filled z p f i.val := by
      intro j hj; rw [hk.data]; exact hs.2 j hj
    have hf := (hs.1.keep hk (by decide)).put (p+i.val) (f i) (by omega)
    exact ⟨_,hz.seq hw,he',hf.save 230 _ (by decide),hz'.next⟩
  obtain ⟨s,hs,hk,hf⟩ := Run.times c m d (divTime u+1) 0 230 (var 1) (bufferBody a b)
    h.dfit (by decide) I init (fun _ _ hi => (hi.1.loc 1 (by decide)).trans h.dim) step
  have ha : HoldsArray s p f := fun i => hf i i.isLt
  have hh := Run.call c s 229 (var 14) (by decide)
    ((hk.loc 14 (by decide)).trans h.base) h.hi ha ok
  rw [mul_zero] at hs
  exact ⟨_,hs.seq hh,(hk.mono (by decide : 229 ≤ 230) le_rfl).save 229 _ (by decide),Store.here ..⟩

end NormANN.Asm
