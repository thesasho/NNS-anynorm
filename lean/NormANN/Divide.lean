import NormANN.Circuit
namespace NormANN.Asm
open WordRam Exp
set_option maxRecDepth 2048

def word_ne {w n : ℕ} (hn : 0 < n) (h : n < modulus w) : word w n ≠ 0 := by
  intro he
  have hh := congrArg BitVec.toNat he
  rw [word_toNat_of_lt h] at hh
  exact hn.ne' hh

def mid : Exp := var 240 + var 241
def nextLow (a b : Five) := sign (var 4) (a - scale mid b) mid (var 240)
def quotientBody (a b : Five) :=
  (assign 240 (nextLow a b)).seq ((assign 241 (op .shr (var 241) 1)).seq
    (assign 242 (var 242 - 1)))
def quotientLoop (a b : Five) := repeatWhile (var 242) (quotientBody a b)

def zExp := factor (var 4) (var 7) 32
def qInit := (assign 240 (-zExp)).seq
  ((assign 241 (zExp+zExp)).seq (assign 242 (32*var 7+2)))
def divide (a b : Five) := qInit.seq (quotientLoop a b)

variable {m : Store w} {a b : Five} {x y : Wide.Digits w} {c : Context d w}

theorem bisect_run (c : Context d w) (hc : (nextLow a b).Small)
    (hw : m.loc 4 = word w w)
    (h : ∀ t, Keep m t 240 → read5 a t = x ∧ read5 b t = y)
    (n : ℕ) (hn : n < modulus w) (lo step : Word w)
    {s : Store w} (hs : Keep m s 240) (hl : s.loc 240 = lo)
    (hp : s.loc 241 = step) (ht : s.loc 242 = word w n) :
    ∃ t, Run c (quotientLoop a b) s t (n*4+1) ∧ Keep m t 240 ∧
      t.loc 240 = Wide.bisect (word w w) x y n lo step := by
  induction n generalizing s lo step with
  | zero =>
    have he : (var 242).eval s = 0 := ht
    exact ⟨s,Run.stop (by decide) he,hs,hl⟩
  | succ n ih =>
    let v := lo+step
    let u := if Wide.signTest (word w w) (x - Wide.scale v y) then v else lo
    let p := unsignedShiftRight step 1
    have hv : mid.eval s = v := by rw [mid,add_eval,var_eval,var_eval,hl,hp]
    have hu : (nextLow a b).eval s = u := by
      rw [nextLow,sign_eval,var_eval,hs.loc 4 (by decide),hw,read_sub,(h s hs).1,
        read_scale,(h s hs).2,hv,var_eval,hl]
    let t := s.set 240 u
    let z := t.set 241 p
    let l := z.set 242 (word w n)
    have h1 := Run.set c s 240 (nextLow a b) u hc hu
    have h2 := Run.set c t 241 (op .shr (var 241) 1) p (by decide) (by
      change unsignedShiftRight (t.loc 241) 1 = _
      unfold t; rw [Store.other _ 240 241 _ (by decide),hp])
    have h3 := Run.set c z 242 (var 242 - 1) (word w n) (by decide) (by
      change z.loc 242 - word w 1 = _
      unfold z t
      rw [Store.other _ 241 242 _ (by decide),Store.other _ 240 242 _ (by decide),ht,
        word_sub _ _ (by omega) (by omega),Nat.succ_sub_one])
    have he : (var 242).eval s ≠ 0 := by rw [var_eval,ht]; exact word_ne (by omega) hn
    have hk : Keep m l 240 :=
      ((hs.save 240 u (by decide)).save 241 p (by decide)).save 242 _ (by decide)
    have hl' : l.loc 240 = u := by
      unfold l z t; rw [Store.other _ 242 240 _ (by decide),Store.other _ 241 240 _ (by decide),Store.here]
    have hp' : l.loc 241 = p := by unfold l z; rw [Store.other _ 242 241 _ (by decide),Store.here]
    obtain ⟨t',hr,hk',hz⟩ := ih (by omega) u p hk hl' hp' (Store.here ..)
    refine ⟨t',?_,hk',?_⟩
    · have hb := Run.seq h1 (Run.seq h2 h3)
      have ht' := Run.more (b := quotientBody a b) (x := var 242) (by decide) he hb hr
      exact ht'.weaken (by omega)
    · rw [Wide.bisect]; exact hz

theorem divide_run (c : Context d w) (hc : (nextLow a b).Small)
    (hw : m.loc 4 = word w w) (hu : m.loc 7 = word w u) (hn : 32*u+2 < modulus w)
    (h : ∀ t, Keep m t 240 → read5 a t = x ∧ read5 b t = y) :
    ∃ t, Run c (divide a b) m t (3+((32*u+2)*4+1)) ∧ Keep m t 240 ∧
      t.loc 240 = Wide.quotient (word w w) x y (32*u) := by
  let z := Wide.power (word w w) (word w (32*u))
  have hz (s : Store w) (hs : Keep m s 240) : zExp.eval s = z := by
    rw [zExp,factor_eval _ _ _ _ (show (var 7).eval s = word w u from
      (hs.loc 7 (by decide)).trans hu),var_eval,hs.loc _ (by decide),hw]; rfl
  let s := m.set 240 (-z)
  let t := s.set 241 (z+z)
  let l := t.set 242 (word w (32*u+2))
  have hs : Keep m s 240 := Keep.set m 240 (-z) <| by decide
  have ht : Keep m t 240 := hs.save 241 (z+z) (by decide)
  have hl : Keep m l 240 := ht.save 242 _ (by decide)
  have h1 := Run.set c m 240 (-zExp) (-z) (by decide) (by rw [neg_eval,hz m (.refl ..)])
  have h2 := Run.set c s 241 (zExp+zExp) (z+z) (by decide) (by rw [add_eval,hz s hs])
  have h3 := Run.set c t 242 (32*var 7+2) (word w (32*u+2)) (by decide) (by
    change word w 32 * t.loc 7 + word w 2 = _
    rw [ht.loc 7 (by decide),hu,word_mul,word_add])
  have h0 := Run.seq h1 (Run.seq h2 h3)
  obtain ⟨v,hv,hk,he⟩ := bisect_run c hc hw h _ hn (-z) (z+z) hl
    (by unfold l t s; rw [Store.other _ 242 240 _ (by decide),Store.other _ 241 240 _ (by decide),Store.here])
    (by unfold l t; rw [Store.other _ 242 241 _ (by decide),Store.here]) (Store.here ..)
  exact ⟨_,h0.seq hv,hk,he⟩
end NormANN.Asm
