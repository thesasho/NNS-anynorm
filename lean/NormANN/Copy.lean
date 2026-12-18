import NormANN.PaintCode
namespace NormANN.Asm
open WordRam Exp
set_option maxRecDepth 4096

def copyBody := (random 58 (var 55 + var 57)).seq (write (var 56+var 57) (var 58))
def copySeed := times 57 (var 11) copyBody

variable {m t : Store w} {c : Context d w}

theorem copy_run (c : Context d w) (m : Store w)
    (hlen : m.loc 11 = word w n) (hs : m.loc 55 = word w a) (ht : m.loc 56 = word w b)
    (lo : c.protectedWords ≤ b) (hi : b+n ≤ c.top) (ha : a+n ≤ c.l.random)
    (hf : c.l.random ≤ modulus w) :
    ∃ t, Run c copySeed m t (duration n 2) ∧ Patch m t 57 b n ∧
      HoldsArray t b (fun i : Fin n => c.ρ (word w (a+i.val))) := by
  let f := fun i : Fin n => c.ρ (word w (a+i.val))
  let I := fun i t => Patch m t 57 b n ∧ Filled t b f i
  have init : I 0 (m.set 57 0) :=
    ⟨⟨(Keep.set m 57 0 (by decide : 57 ≤ (57:Slot).val)).loc,fun _ _ => rfl⟩,fun _ h => by omega⟩
  have step (i : Fin n) (s : Store w) (h : I i.val s) (he : s.loc 57 = word w i.val) :
      ∃ t, Run c copyBody s t 2 ∧ t.loc 57 = word w i.val ∧ I (i.val+1) (t.set 57 (word w (i.val+1))) := by
    have hv := add_ptr s ((h.1.loc _ (by decide)).trans hs) he
    have hr := Run.random c s 58 (var 55+var 57) (by decide)
      (by rw [hv,word_toNat_of_lt (by omega)]; omega)
    rw [hv] at hr
    let t := s.set 58 (f i)
    have h57 : t.loc 57 = word w i.val := (Store.other s 58 57 _ (by decide)).trans he
    have h56 : t.loc 56 = word w b :=
      (Store.other s 58 56 _ (by decide)).trans ((h.1.loc _ (by decide)).trans ht)
    have hw := Run.write c t (var 56 + var 57) (var 58) (by decide) (by decide)
      (add_ptr t h56 h57) (by omega) (by omega)
    rw [var_eval,show t.loc 58 = f i from Store.here ..] at hw
    have run := hr.seq hw
    refine ⟨_,run,h57,⟨?_,?_⟩,h.2.next⟩
    · intro j hj
      have h57' : j ≠ 57 := by intro e; subst j; exact (by decide : ¬ (57:Slot).val < 57) hj
      have h58 : j ≠ 58 := by intro e; subst j; exact (by decide : ¬ (58:Slot).val < 57) hj
      rw [Store.other _ _ _ _ h57']
      exact (Store.other s 58 j _ h58).trans (h.1.loc _ hj)
    · intro j hj
      exact (update_other s.data (b+i.val) j (f i) (by omega)).trans (h.1.data _ hj)
  have fit : n < modulus w := by have := c.space; have := c.fits; omega
  obtain ⟨t,hr,hk,hg⟩ := Run.times c m n 2 0 57 (var 11) copyBody fit (by decide)
    I init (fun _ _ h => (h.1.loc 11 (by decide)).trans hlen) step
  rw [mul_zero] at hr
  exact ⟨_,hr,hk,fun i => hg i i.isLt⟩

theorem HoldsArray.decoded {f : Fin n → Word w} (h : HoldsArray t b f)
    (codec : Codec w α n) (data : ℕ → Word w) (he : ∀ i, f i = data (a+i.val)) :
    codec.read t.data b = codec.read data a := by
  unfold Codec.read
  rw [show (fun i : Fin n => t.data (b+i.val)) = fun i => data (a+i.val) from
    funext fun i => (h i).trans (he i)]

theorem copy_sample (c : Context d w) (m : Store w) (S : Setup d) (hw : 10*digits d S.k ≤ w)
    (hlen : m.loc 11 = word w (sampleWords d S.k)) (hs : m.loc 55 = word w a) (ht : m.loc 56 = word w b)
    (lo : c.protectedWords ≤ b) (hi : b+sampleWords d S.k ≤ c.top)
    (ha : a+sampleWords d S.k ≤ c.l.random) (hf : c.l.random ≤ modulus w) :
    ∃ t, Run c copySeed m t (duration (sampleWords d S.k) 2) ∧ Patch m t 57 b (sampleWords d S.k) ∧
      (S.sampleCodec hw).read t.data b = (S.sampleCodec hw).get c.ρ a := by
  obtain ⟨t,hr,hk,hg⟩ := copy_run c m hlen hs ht lo hi ha hf
  exact ⟨_,hr,hk,hg.decoded _ (Codec.raw c.ρ) (a := a) (fun _ => rfl)⟩

end NormANN.Asm
