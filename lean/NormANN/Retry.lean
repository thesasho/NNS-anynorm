import NormANN.AttemptCode
namespace NormANN.Asm
open WordRam Exp Wide
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def retryGuard := mux .eq (var 121) 0 (var 111) 0
def bumpDraw := (assign 110 (var 110 + var 1)).seq (assign 111 (var 111 - 1))
def retries := repeatWhile retryGuard (attemptCode.seq bumpDraw)
def retryInit := (assign 110 (var 90)).seq ((assign 111 (20*var 7)).seq (assign 121 0))
def retryCode := retryInit.seq retries
def retryTime (d u : ℕ) := 3+(20*u*(1+(tryTime d u+2))+1)
def retryCalls (d u : ℕ) := 20*u*(1+d*2)

structure Active (c : Context d w) (m : Store w) (S : Setup d) (N : John d)
    (x z : Tuple d) (b : ℕ) (j : Fin (levels d)) (v : Tuple d) : Prop extends
    Eval c m S N x z (b+3*d) b j, Layout c m b where
  vec : HoldsArray m b (bits w v)
  inside : Box 2 (IntMap.lift (IntMap.U (digits d S.k)) v)

def Draws (m : Store w) (a : ℕ) (ω : Fin n → (config u).Draw d) :=
  ∀ i, DrawAt (u := u) m (a+d*i.val) (ω i)

variable {m t : Store w} {c : Context d w} {S : Setup d} {N : John d} {x z v : Tuple d}
    {j : Fin (levels d)}

theorem Active.frame (h : Active c m S N x z b j v) (ht : Front m t k q)
    (hk : 74 ≤ k) (hq : b+d ≤ q) : Active c t S N x z b j v :=
  ⟨h.toEval.frame ht (by omega) (by omega),h.toLayout.frame ht hk,h.vec.frame ht hq,h.inside⟩

theorem Draws.frame {ω : Fin n → (config u).Draw d} (h : Draws m a ω)
    (ht : Front m t k q) (ha : a+d*n ≤ q) : Draws t a ω := by
  intro i l
  have hi := Nat.mul_le_mul_left d i.isLt
  rw [Nat.mul_succ] at hi
  rw [ht.data _ (by omega)]
  exact h i l

theorem retry_guard {m : Store w} : retryGuard.eval m =
    if m.loc 121 = 0 then m.loc 111 else 0 := by
  simp only [retryGuard,eval,Comparison.test,beq_iff_eq]
  rfl

theorem retry_run (h : Active c m S N x z b j v)
    (ω : Fin n → (chosen d S.k).Draw d) (hd : Draws (u := digits d S.k) m a ω)
    (ha : a+d*n ≤ b) (hn : n < modulus w)
    (hp : m.loc 110 = word w a) (hc : m.loc 111 = word w n) (hz : m.loc 121 = 0) :
    let u := digits d S.k
    ∃ t, Run c retries m t (n*(1+(tryTime d u+2))+1) (n*(1+d*2)) ∧ Front m t 110 (b+2*d) ∧
      Output t b (firstSome (attempt (word w w) u (costFn w S x z j) (bits w v)) n ω) := by
  let u := digits d S.k
  let f := attempt (word w w) u (costFn w S x z j) (bits w v)
  induction n generalizing a m with
  | zero =>
    have he : retryGuard.eval m = 0 := by rw [retry_guard,if_pos hz,hc]; rfl
    simp only [zero_mul,zero_add,firstSome]
    exact ⟨_,Run.stop (by decide) he,Front.refl ..,hz⟩
  | succ n ih =>
    have hg : retryGuard.eval m ≠ 0 := by
      rw [retry_guard,if_pos hz,hc]; exact word_ne (by omega) hn
    rw [Nat.mul_succ] at ha
    have h0 : DrawAt (u := u) m a (ω 0) := by
      simpa only [Fin.val_zero,mul_zero,add_zero] using hd 0
    have ht : Trial c m S N x z b j (bits w v) (ω 0) :=
      ⟨h.toEval,h.toLayout,h.vec,a,hp,by omega,h0⟩
    obtain ⟨s,hs,hk,he⟩ := attempt_run ht (h.toEval.safe h.inside _)
    let t := s.set 110 (word w (a+d))
    let l := t.set 111 (word w n)
    have ht' := Run.set c s 110 (var 110+var 1) (word w (a+d)) (by decide) (by
      rw [add_eval,var_eval,var_eval,hk.loc _ (by decide),hp,hk.loc _ (by decide),h.ready.dim,word_add])
    have hl := Run.set c t 111 (var 111-1) (word w n) (by decide) (by
      rw [sub_eval,var_eval,show t.loc 111 = _ from Store.other s 110 111 _ (by decide),
        hk.loc _ (by decide),hc,nat_eval,word_sub (n+1) 1 (by omega) (by omega),Nat.succ_sub_one])
    have run := hs.seq (ht'.seq hl)
    have hf : Front m l 110 (b+2*d) :=
      ((hk.mono (by decide : 110 ≤ 120) le_rfl).save 110 _ (by decide)).save 111 _ (by decide)
    have hv : l.loc 121 = s.loc 121 := by
      unfold l t; rw [Store.other _ 111 121 _ (by decide),Store.other _ 110 121 _ (by decide)]
    have hrun : Run c (attemptCode.seq bumpDraw) m l (tryTime d (digits d S.k)+2) (1+d*2) := run
    change Output s b (f (ω 0)) at he
    change ∃ t, Run c retries m t _ _ ∧ Front m t 110 (b+2*d) ∧ Output t b (firstSome f (n+1) ω)
    rw [firstSome]
    cases ho : f (ω 0) with
    | some g =>
      rw [ho] at he
      have stop : retryGuard.eval l = 0 := by rw [retry_guard,hv,if_neg he.1]
      have hs' := Run.stop (c := c) (b := attemptCode.seq bumpDraw) (by decide) stop
      have hd' := Run.more (by decide) hg hrun hs'
      refine ⟨l,?_,hf,?_,he.2⟩
      · rw [Nat.succ_mul n,Nat.succ_mul n]
        exact (hd'.weaken (by omega)).relax (by omega)
      · rw [hv]; exact he.1
    | none =>
      rw [ho] at he
      have hnext : Draws (u := u) l (a+d) (fun i : Fin n => ω i.succ) := by
        intro i
        have hh := hd.frame hf (by rw [Nat.mul_succ]; omega) i.succ
        rw [Fin.val_succ,Nat.mul_succ,show a+(d*i.val+d) = a+d+d*i.val by omega] at hh
        exact hh
      obtain ⟨r,hr,hg',hv'⟩ := ih (h.frame hf (by decide) (by omega)) _ hnext
        (by omega) (by omega) (by unfold l t; rw [Store.other _ 111 110 _ (by decide),Store.here])
        (Store.here ..) (hv.trans he)
      have hd' := Run.more (by decide) hg hrun hr
      refine ⟨r,?_,hf.trans hg' le_rfl le_rfl,hv'⟩
      rw [Nat.succ_mul n,Nat.succ_mul n]
      exact (hd'.weaken (by omega)).relax (by omega)

theorem block_run (h : Active c m S N x z b j v)
    (ω : (chosen d S.k).Block d) (hd : Draws (u := digits d S.k) m a ω)
    (ha : a+d*(20*digits d S.k) ≤ b) (hp : m.loc 90 = word w a) :
    let u := digits d S.k
    ∃ t, Run c retryCode m t (retryTime d u) (retryCalls d u) ∧ Front m t 110 (b+2*d) ∧
      Output t b (firstSome (attempt (word w w) u (costFn w S x z j) (bits w v)) (20*u) ω) := by
  let u := digits d S.k
  let s := m.set 110 (word w a)
  let t := s.set 111 (word w (20*u))
  let l := t.set 121 0
  have hf : Front m l 110 (b+2*d) :=
    (((Keep.set m 110 _ (by decide : 110 ≤ (110:Slot).val)).save 111 _ (by decide)).save 121 _ (by decide)).front _
  have h1 := Run.set c m 110 (var 90) (word w a) (by decide) hp
  have h2 := Run.set c s 111 (20*var 7) (word w (20*u)) (by decide) (by
    rw [mul_eval,var_eval,show s.loc 7 = _ from Store.other m 110 7 _ (by decide),h.ready.scale,nat_eval,word_mul])
  have h3 := Run.set c t 121 0 0 (by decide) rfl
  have hn : 20*u < modulus w := by have := h.ready.count; unfold u; omega
  have hh : a+d*(chosen d S.k).retries ≤ b := ha
  obtain ⟨r,hr,hg,he⟩ := retry_run (h.frame hf (by decide) (by omega)) ω
    (hd.frame hf (hh.trans (Nat.le_add_right ..))) hh hn
    (by unfold l t s; rw [Store.other _ 121 110 _ (by decide),Store.other _ 111 110 _ (by decide),Store.here])
    (by unfold l t; rw [Store.other _ 121 111 _ (by decide),Store.here]; rfl) (Store.here ..)
  have run := (h1.seq (h2.seq h3)).seq hr
  rw [show 0+(0+0) = (0:ℕ) by rfl,zero_add] at run
  exact ⟨_,run,hf.trans hg le_rfl le_rfl,he⟩

end NormANN.Asm
