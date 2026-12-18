import NormANN.Iterations
namespace NormANN.Asm
open WordRam Exp Wide
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def clear := (overwrite 100 72 (var 1) 0).seq (overwrite 100 71 (var 1) 0)
def loopInit := (assign 90 (var 80)).seq ((assign 91 (fac 14)).seq (assign 92 1))
def scaleCode := clear.seq (loopInit.seq iterations)
def rounds (u : ℕ) := (2^u)^14
def scaleSpan (d u : ℕ) := chunk d u * rounds u
def scaleTime (d u : ℕ) := (duration d 1+duration d 1)+(3+iterTime d u (rounds u))
def scaleCalls (d u : ℕ) := rounds u*retryCalls d u
def solved (m : Store w) (b : ℕ) (o : Option (SmallVec w d)) :=
  match o with
  | none => m.loc 92 = 0
  | some y => m.loc 92 ≠ 0 ∧ HoldsArray m (b+d) y

variable {m : Store w} {c : Context d w} {S : Setup d} {N : John d} {x z : Tuple d}
    {j : Fin (levels d)}

theorem clear_run (r : Ready c m u (b+3*d)) (h : Layout c m b) :
    ∃ t, Run c clear m t (duration d 1+duration d 1) ∧ Front m t 100 b ∧
      HoldsArray t b (0 : SmallVec w d) ∧ HoldsArray t (b+d) (0 : SmallVec w d) := by
  have lo := h.lo; have hi := r.hi
  obtain ⟨s,hs,hk,he⟩ := overwrite_run c m 100 72 (var 1) 0 (0 : SmallVec w d)
    (by decide) (by decide) (by decide) h.acc (by omega) (by omega)
    (fun t ht => (ht.loc 1 (by decide)).trans r.dim) (fun _ _ _ _ => rfl)
  have r' := r.frame hk.front (by decide)
  have h' := h.frame hk.front (by decide)
  obtain ⟨t,ht,hf,hp⟩ := overwrite_run c s 100 71 (var 1) 0 (0 : SmallVec w d)
    (by decide) (by decide) (by decide) h'.read lo (by omega)
    (fun t ht => (ht.loc 1 (by decide)).trans r'.dim) (fun _ _ _ _ => rfl)
  exact ⟨_,hs.seq ht,(hk.front.mono le_rfl (Nat.le_add_right ..)).trans hf.front le_rfl le_rfl,
    hp,hf.after he le_rfl⟩

theorem cap_power (h : Cap w u) (hp : p ≤ 32) :
    Wide.factor (word w w) u p = word w ((2^u)^p) ∧ (2^u)^p < modulus w := by
  have hm := Nat.mul_le_mul_right u hp
  have hb := h.bits
  rw [Wide.factor,Wide.power_eq (by omega : p*u ≤ w),← pow_mul,mul_comm p]
  exact ⟨rfl,Nat.pow_lt_pow_right (by decide) (by rw [mul_comm u]; omega)⟩

def solver (w : ℕ) (S : Setup d) (x z : Tuple d) (j : Fin (levels d)) (ω : (chosen d S.k).Tape d) :=
  Wide.iterate (word w w) (digits d S.k) (costFn w S x z j) (rounds (digits d S.k)) 0 ω

theorem scale_run (h : Eval c m S N x z (b+3*d) b j) (lay : Layout c m b)
    (ω : (chosen d S.k).Tape d) (ht : TapeAt (u := digits d S.k) m a ω)
    (ha : a+scaleSpan d (digits d S.k) ≤ b) (hp : m.loc 80 = word w a) :
    let u := digits d S.k
    ∃ t, Run c scaleCode m t (scaleTime d u) (scaleCalls d u) ∧ Front m t 90 b ∧
      solved t b (solver w S x z j ω) := by
  let u := digits d S.k
  obtain ⟨s,hs,hk,hx,hacc⟩ := clear_run h.ready lay
  let t := s.set 90 (word w a)
  let l := t.set 91 (word w (rounds u))
  let m' := l.set 92 1
  have h1 := Run.set c s 90 (var 80) _ (by decide) ((hk.loc _ (by decide)).trans hp)
  have ht' : Front m t 90 b := (hk.mono (by decide : 90 ≤ 100) le_rfl).save 90 _ (by decide)
  have hcap := cap_power h.cap (by decide : 14 ≤ 32)
  have h2 := Run.set c t 91 (fac 14) (word w (rounds u)) (by decide)
    (((h.ready.frame ht' (by decide)).fac 14).trans hcap.1)
  have h3 := Run.set c l 92 1 1 (by decide) rfl
  have hg : Front m m' 90 b := (ht'.save 91 _ (by decide)).save 92 _ (by decide)
  have g : Active c m' S N x z b j 0 := by
    refine ⟨h.frame hg (by decide) le_rfl,lay.frame hg (by decide),?_,?_⟩
    · rw [bits_zero]; exact hx
    · intro i; simp
  have hp' : m'.loc 90 = word w a := by
    unfold m' l t; rw [Store.other _ 92 90 _ (by decide),Store.other _ 91 90 _ (by decide),Store.here]
  have hc' : m'.loc 91 = word w (rounds u) := by
    unfold m' l; rw [Store.other _ 92 91 _ (by decide),Store.here]
  have hz : m'.loc 92 ≠ 0 := by unfold m'; rw [Store.here]; simp [Nat.ne_of_gt h.ready.pos]
  obtain ⟨r,hr,hg',he⟩ := iterations_run g (acc := 0) hacc ω (ht.frame hg ha) ha hcap.2 hp' hc' hz
  have run := hs.seq ((h1.seq (h2.seq h3)).seq hr)
  simp only [zero_add] at run
  refine ⟨_,run,hg.trans hg' le_rfl le_rfl,?_⟩
  rw [bits_zero] at he
  change outcome r b 0 (solver w S x z j ω) at he
  cases ho : solver w S x z j ω with
  | none => rw [ho] at he; exact he
  | some y =>
    have hh : (0 : SmallVec w d)+y = y := by funext i; exact BitVec.zero_add _
    rw [ho,outcome,hh] at he; exact he

end NormANN.Asm
