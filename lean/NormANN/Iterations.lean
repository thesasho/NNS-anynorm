import NormANN.Advance
namespace NormANN.Asm
open WordRam Exp Wide
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def chunk (d u : ℕ) := d*(20*u)
def TapeAt (m : Store w) (a : ℕ) (ω : Fin n → (config u).Block d) :=
  ∀ i, Draws (u := u) m (a+chunk d u*i.val) (ω i)

def iterGuard := mux .eq (var 92) 0 0 (var 91)
def bumpBlock := (assign 90 (var 90 + var 1*(20*var 7))).seq (assign 91 (var 91-1))
def iterations := repeatWhile iterGuard (advanceCode.seq bumpBlock)
def iterTime (d u n : ℕ) := n*(1+(advanceTime d u+2))+1
def outcome (m : Store w) (b : ℕ) (acc : SmallVec w d) (o : Option (SmallVec w d)) :=
  match o with
  | none => m.loc 92 = 0
  | some y => m.loc 92 ≠ 0 ∧ HoldsArray m (b+d) (acc+y)

variable {m t : Store w} {c : Context d w} {S : Setup d} {N : John d} {x z v : Tuple d}
    {j : Fin (levels d)}

theorem TapeAt.frame {ω : Fin n → (config u).Block d} (h : TapeAt (u := u) m a ω)
    (ht : Front m t k q) (ha : a+chunk d u*n ≤ q) : TapeAt (u := u) t a ω := by
  intro i
  have hi := Nat.mul_le_mul_left (chunk d u) i.isLt
  rw [Nat.mul_succ] at hi
  apply (h i).frame ht
  change a+chunk d u*i.val+chunk d u ≤ q
  omega

theorem iter_guard {m : Store w} : iterGuard.eval m =
    if m.loc 92 = 0 then 0 else m.loc 91 := by
  simp only [iterGuard,eval,Comparison.test,beq_iff_eq]
  rfl

theorem iterations_run (h : Active c m S N x z b j v) {acc : SmallVec w d} (hs : HoldsArray m (b+d) acc)
    (ω : Fin n → (chosen d S.k).Block d) (ht : TapeAt (u := digits d S.k) m a ω)
    (ha : a+chunk d (digits d S.k)*n ≤ b) (hn : n < modulus w)
    (hp : m.loc 90 = word w a) (hc : m.loc 91 = word w n) (hz : m.loc 92 ≠ 0) :
    let u := digits d S.k
    ∃ t, Run c iterations m t (iterTime d u n) (n*retryCalls d u) ∧ Front m t 90 b ∧
      outcome t b acc (Wide.iterate (word w w) u (costFn w S x z j) n (bits w v) ω) := by
  induction n generalizing a v acc m with
  | zero =>
    have he : iterGuard.eval m = 0 := by rw [iter_guard,if_neg hz,hc]; rfl
    simp only [iterTime,zero_mul,zero_add,Wide.iterate]
    refine ⟨_,Run.stop (by decide) he,Front.refl ..,hz,?_⟩
    have he' : acc + (0 : SmallVec w d) = acc := by funext i; exact BitVec.add_zero _
    rw [he']; exact hs
  | succ n ih =>
    let u := digits d S.k
    let k := chunk d u
    have hm : iterGuard.eval m ≠ 0 := by
      rw [iter_guard,if_neg hz,hc]; exact word_ne (by omega) hn
    rw [Nat.mul_succ] at ha
    have h0 : Draws (u := u) m a (ω 0) := by
      simpa only [Fin.val_zero,mul_zero,add_zero] using ht 0
    obtain ⟨s,hr,hf,he⟩ := advance_run h hs (ω 0) h0
      (show a+chunk d (digits d S.k) ≤ b by omega) hp hz
    let t := s.set 90 (word w (a+k))
    let l := t.set 91 (word w n)
    have ht' := Run.set c s 90 (var 90+var 1*(20*var 7)) (word w (a+k)) (by decide) (by
      rw [add_eval,var_eval,hf.loc _ (by decide),hp,mul_eval,var_eval,hf.loc _ (by decide),h.ready.dim,
        mul_eval,var_eval,hf.loc _ (by decide),h.ready.scale,nat_eval,word_mul,word_mul,word_add]; rfl)
    have hl := Run.set c t 91 (var 91-1) (word w n) (by decide) (by
      rw [sub_eval,var_eval,show t.loc 91 = _ from Store.other s 90 91 _ (by decide),
        hf.loc _ (by decide),hc,nat_eval,word_sub (n+1) 1 (by omega) (by omega),Nat.succ_sub_one])
    have run := hr.seq (ht'.seq hl)
    have hg : Front m l 90 b :=
      ((hf.mono (by decide : 90 ≤ 92) le_rfl).save 90 _ (by decide)).save 91 _ (by decide)
    have hv : l.loc 92 = s.loc 92 := by
      unfold l t; rw [Store.other _ 91 92 _ (by decide),Store.other _ 90 92 _ (by decide)]
    have hrun : Run c (advanceCode.seq bumpBlock) m l (advanceTime d (digits d S.k)+2)
        (retryCalls d (digits d S.k)) := run
    dsimp only
    rw [Wide.iterate]
    cases ho : advance (word w w) (digits d S.k) (costFn w S x z j) (bits w v) (ω 0) with
    | none =>
      rw [ho] at he
      have stop : iterGuard.eval l = 0 := by rw [iter_guard,if_pos (hv.trans he)]
      have hs' := Run.stop (c := c) (b := advanceCode.seq bumpBlock) (by decide) stop
      have hd' := Run.more (by decide) hm hrun hs'
      refine ⟨l,?_,hg,hv.trans he⟩
      rw [iterTime,Nat.succ_mul n,Nat.succ_mul n]
      exact (hd'.weaken (by omega)).relax (by omega)
    | some y =>
      rw [ho] at he
      obtain ⟨v',hin,hv'⟩ := h.next _ ho
      have g : Active c l S N x z b j v' :=
        ⟨h.toEval.frame hg (by decide) le_rfl,h.toLayout.frame hg (by decide),by rw [hv']; exact he.2.1,hin⟩
      have hnext : TapeAt (u := u) l (a+k) (fun i : Fin n => ω i.succ) := by
        intro i
        have hh := ht.frame hg (by rw [Nat.mul_succ]; exact ha) i.succ
        rw [Fin.val_succ,Nat.mul_succ] at hh
        rw [show a+k+chunk d u*i.val = a+(chunk d u*i.val+chunk d u) by unfold k; omega]
        exact hh
      obtain ⟨r,hrr,hg',ho'⟩ := ih g (acc := acc+bits w v) he.2.2 _ hnext
        (by unfold k u; omega) (by omega)
        (by unfold l t; rw [Store.other _ 91 90 _ (by decide),Store.here])
        (Store.here ..) (by rw [hv]; exact he.1)
      have hd' := Run.more (by decide) hm hrun hrr
      refine ⟨r,?_,hg.trans hg' le_rfl le_rfl,?_⟩
      · rw [iterTime,Nat.succ_mul n,Nat.succ_mul n]
        unfold iterTime at hd'
        exact (hd'.weaken (by omega)).relax (by omega)
      · rw [Option.bind_some,← hv']
        cases hit : Wide.iterate (word w w) (digits d S.k) (costFn w S x z j) n (bits w v') (fun i => ω i.succ) with
        | none => rw [hit] at ho'; exact ho'
        | some q =>
          simp only [Option.map_some,outcome]
          have eq : acc + (bits w v + q) = acc + bits w v + q := by
            funext i; exact (BitVec.add_assoc _ _ _).symm
          rw [eq]; rw [hit] at ho'; exact ho'

end NormANN.Asm
