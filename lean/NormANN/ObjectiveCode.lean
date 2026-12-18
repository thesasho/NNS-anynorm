import NormANN.DistanceCode
namespace NormANN.Asm
open WordRam Exp
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def fac (p : ℕ) := factor (var 4) (var 7) p
def drawWord := get (var 110 + var 230) % fac 10
def shifted := get (var 71 + var 230) * fac 4 + 16*(drawWord + 1)
def sample := shifted + mux .eq (var 230) (var 150) (var 151) 0
def offset := 16*fac 19
def numerator := scale (fac 31) (scale offset (scale (fac 32) (diff (var 230))) -
  scale (sample * pow (var 4) (var 70)) (bank 65))
def divisor := scale offset (bank 65)
def sqExp := var 200 + sample * sample
def squares := (assign 200 0).seq (times 230 (var 1) (assign 200 sqExp))
def reply := ash (var 4) (512 * fac 7 * var 229 + var 200 + 16*fac 12) (12*var 7+5)
def evaluateAt := squares.seq ((bufCall numerator divisor).seq (assign 160 reply))
def evalTime (d u : ℕ) := (1+duration d 1)+(bufTime d u+1)

variable {m t : Store w} {c : Context d w}

def Sampled (m : Store w) (p : ℕ) (y : Fin d → Word w) :=
  ∀ (i : Fin d) (t : Store w), Front m t 160 p → t.loc 230 = word w i.val → sample.eval t = y i

theorem Sampled.frame {y : Fin d → Word w} (h : Sampled m p y) (ht : Front m t 160 p) :
    Sampled t p y := fun i v hv => h i v (ht.trans hv le_rfl le_rfl)

theorem square_fold (y : Fin d → Word w) (a : Word w) :
    (List.finRange d).foldl (fun s i => s+y i*y i) a = a+Wide.sumSquares y := by
  induction d generalizing a with
  | zero => simp [Wide.sumSquares]
  | succ d ih =>
    rw [List.finRange_succ,List.foldl_cons,List.foldl_map,Wide.sumSquares]
    exact (ih (fun i => y i.succ) _).trans (BitVec.add_assoc ..)

theorem squares_run (h : Ready c m u p) {y : Fin d → Word w} (hy : Sampled m p y) :
    ∃ t, Run c squares m t (1+duration d 1) ∧ Keep m t 200 ∧ t.loc 200 = Wide.sumSquares y := by
  let f := fun a i => a + y i*y i
  let I := fun i (t : Store w) => Keep m t 200 ∧ t.loc 200 = folded f 0 i
  let s := m.set 200 0
  have init : I 0 (s.set 230 0) := by
    refine ⟨(Keep.set m 200 0 (by decide : 200 ≤ (200:Slot).val)).save _ _ (by decide),?_⟩
    rw [Store.other _ 230 200 _ (by decide),folded_zero]; exact Store.here ..
  have step (i : Fin d) (t : Store w) (ht : I i.val t) (he : t.loc 230 = word w i.val) :
      ∃ v, Run c (assign 200 sqExp) t v 1 ∧ v.loc 230 = word w i.val ∧
        I (i.val+1) (v.set 230 (word w (i.val+1))) := by
    have hv := hy i t ((ht.1.mono (by decide : 160 ≤ 200)).front p) he
    have hh := Run.set c t 200 sqExp (folded f 0 (i.val+1)) (by decide)
      (by rw [sqExp,add_eval,mul_eval,hv,var_eval,ht.2,folded_step])
    refine ⟨_,hh,?_,(ht.1.save 200 _ (by decide)).save 230 _ (by decide),?_⟩
    · rw [Store.other _ 200 230 _ (by decide),he]
    · rw [Store.other _ 230 200 _ (by decide),Store.here]
  obtain ⟨t,ht,hk,hv⟩ := Run.times c s d 1 0 230 (var 1) (assign 200 sqExp)
    h.dfit (by decide) I init (fun _ _ g => (g.1.loc 1 (by decide)).trans h.dim) step
  rw [mul_zero] at ht
  rw [folded_all] at hv
  unfold f at hv
  rw [square_fold] at hv
  exact ⟨_,(Run.set c m 200 0 0 (by decide) rfl).seq ht,hk,hv.trans (BitVec.zero_add _)⟩

theorem Ready.fac (h : Ready c m u p) (q : ℕ) :
    (Asm.fac q).eval m = Wide.factor (word w w) u q := by
  rw [Asm.fac,factor_eval m _ _ _ (show (var 7).eval m = word w u from h.scale),var_eval,h.width]

def normalized (w u : ℕ) (x z : Tuple d) :=
  fun i => Wide.scale (Wide.factor (word w w) u 32) (difference w x z i)

def den (w : ℕ) (S : Setup d) (x z : Tuple d) :=
  Wide.normal (word w w) (word w S.B) (word w S.R) (digits d S.k) S.oracle (difference w x z)

structure Eval (c : Context d w) (m : Store w) (S : Setup d) (N : John d)
    (x z : Tuple d) (p l : ℕ) (j : Fin (levels d)) : Prop extends Inputs c m S N x z p l where
  denom : read5 (bank 65) m = den w S x z
  level : m.loc 70 = word w j.val

variable {S : Setup d} {N : John d} {x z : Tuple d} {j : Fin (levels d)}
theorem Eval.frame (h : Eval c m S N x z p l j) (hg : Front m t n q)
    (hn : 71 ≤ n) (hq : l ≤ q) : Eval c t S N x z p l j :=
  ⟨h.toInputs.frame hg (by omega) hq,
    ((hg.mono (by omega : 71 ≤ n) le_rfl).bank (by decide) (by decide)).trans h.denom,
    (hg.loc _ (by change 70 < n; omega)).trans h.level⟩

theorem divide_small : (nextLow numerator divisor).Small := by decide
theorem reply_small : reply.Small := by decide

def costFn (w : ℕ) (S : Setup d) (x z : Tuple d) (j : Fin (levels d)) :=
  Wide.objective (word w w) (digits d S.k) j.val S.oracle
    (normalized w (digits d S.k) x z) (den w S x z)

theorem eval_run (h : Eval c m S N x z p l j) {y : Fin d → Word w} (hy : Sampled m p y)
    (ok : Wide.ValidCall S.oracle (32*digits d S.k)
      (Wide.args (word w w) (digits d S.k) j.val (normalized w (digits d S.k) x z) (den w S x z) y)) :
    ∃ t, Run c evaluateAt m t (evalTime d (digits d S.k)) 1 ∧
      Front m t 160 p ∧ t.loc 160 = costFn w S x z j y := by
  let u := digits d S.k
  let F := Wide.factor (word w w) u
  let b := word w 16 * F 19
  let A := fun i => Wide.scale (F 31)
    (Wide.scale b (normalized w u x z i) - Wide.scale (y i * Wide.power (word w w) (word w j.val)) (den w S x z))
  let B := fun _ : Fin d => Wide.scale b (den w S x z)
  obtain ⟨s,hs,hk,he⟩ := squares_run h.ready hy
  have hr (i : Fin d) (t : Store w) (ht : Front s t 230 p) (hi : t.loc 230 = word w i.val) :
      read5 numerator t = A i ∧ read5 divisor t = B i := by
    have hg := (hk.front p).trans ht (by decide) le_rfl
    have g := h.frame hg (by decide) h.le
    have hv := hy i t (hg.mono (by decide) le_rfl) hi
    have hb : offset.eval t = b := by rw [offset,mul_eval,nat_eval,g.ready.fac]
    rw [numerator,read_scale,read_sub,read_scale,read_scale,
        diff_eq (Keep.refl t 62) (i := i) (e := var 230) hi,g.toInputs.delta_read,
        read_scale,mul_eval,hv,pow_eval,var_eval,g.ready.width,var_eval,g.level,g.denom,
        divisor,read_scale,hb,g.denom,g.ready.fac,g.ready.fac]
    exact ⟨rfl,rfl⟩
  have ho : Wide.ValidCall c.a c.b (fun i => Wide.quotient (word w w) (A i) (B i) (32*u)) := by
    rw [h.oracle,h.ready.prec]; exact ok
  obtain ⟨t,ht,hg,hv⟩ := buffer_run (h.ready.frame (hk.front p) (by decide)) divide_small A B hr ho
  have gf := (hk.front p).trans hg (by decide) le_rfl
  have r := h.ready.frame gf (by decide)
  have eq : reply.eval t = costFn w S x z j y := by
    rw [reply,ash_eval,add_eval,add_eval,mul_eval,mul_eval,mul_eval,
      r.fac,r.fac,var_eval,r.width,var_eval,hv,h.oracle,var_eval,hg.loc _ (by decide),he,
      add_eval,mul_eval,var_eval,r.scale,nat_eval  _ 12,nat_eval _ 5,word_mul,word_add]
    rfl
  have ht' := Run.set c t 160 reply _ reply_small eq
  have out := hs.seq (ht.seq ht')
  exact ⟨_,out,(gf.mono (by decide : 160 ≤ 200) le_rfl).save 160 _ (by decide),Store.here ..⟩

end NormANN.Asm
