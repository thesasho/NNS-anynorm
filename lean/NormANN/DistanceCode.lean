import NormANN.Buffer
namespace NormANN.Asm
open WordRam Exp
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def Image (m : Store w) (b : ℕ) (x : Tuple d) :=
  ∀ (i : Fin d) (j : Fin 4), m.data (b+4*i.val+j.val) = encoded w (x i) j

def At (m : Store w) (addr : Slot) (x : Tuple d) (bound : ℕ) :=
  ∃ b, m.loc addr = word w b ∧ b+4*d ≤ bound ∧ Image m b x

def difference (w : ℕ) (x z : Tuple d) :=
  Wide.difference (word w w) (fun i => encoded w (x i)) (fun i => encoded w (z i))

variable {c : Context d w} {m t : Store w} {x z : Tuple d} {S : Setup d} {N : John d}

theorem Image.frame (h : Image m b x) (g : Front m t n p) (hb : b+4*d ≤ p) :
    Image t b x := fun i j => (g.data _ (by omega)).trans (h i j)

theorem At.frame (h : At m j x l) (g : Front m t n p) (hj : j.val < n) (hl : l ≤ p) :
    At t j x l := by
  obtain ⟨b,ha,hb,hx⟩ := h
  exact ⟨_,(g.loc _ hj).trans ha,hb,hx.frame g (by omega)⟩

theorem At.read (h : At m j x l) (hl : l < modulus w) :
    source m j d = fun i => encoded w (x i) := by
  obtain ⟨b,ha,hb,hx⟩ := h
  funext i k
  rw [source,ha,word_mul,word_add,word_add,word_toNat_of_lt (by omega)]
  exact hx i k

theorem delta_eq (hw : m.loc 4 = word w w) (hx : At m 60 x l) (hz : At m 61 z l)
    (hl : l < modulus w) : delta m d = difference w x z := by
  rw [delta,hw,hx.read hl,hz.read hl]; rfl

structure Inputs (c : Context d w) (m : Store w) (S : Setup d) (N : John d)
    (x z : Tuple d) (p l : ℕ) : Prop where
  ready : Ready c m (digits d S.k) p
  valid : S.Valid N
  cap : Wide.Cap w (digits d S.k)
  oracle : c.a = S.oracle
  exp : m.loc 3 = word w S.B
  radius : m.loc 13 = word w S.R
  bw : S.B ≤ w
  xBox : InBox (2*S.B) x
  zBox : InBox (2*S.B) z
  xAt : At m 60 x l
  zAt : At m 61 z l
  le : l ≤ p

namespace Inputs
variable (h : Inputs c m S N x z p l)
include h

theorem frame (g : Front m t n q) (hn : 62 ≤ n) (hq : l ≤ q) : Inputs c t S N x z p l :=
  ⟨h.ready.frame g (by omega),h.valid,h.cap,h.oracle,(g.loc _ (by change 3 < n; omega)).trans h.exp,
    (g.loc _ (by change 13 < n; omega)).trans h.radius,h.bw,h.xBox,h.zBox,
    h.xAt.frame g (by change 60 < n; omega) hq,h.zAt.frame g (by change 61 < n; omega) hq,h.le⟩

theorem delta_read : delta m d = difference w x z :=
  delta_eq h.ready.width h.xAt h.zAt (by have := h.ready.fit; have := h.le; omega)

theorem rep (i : Fin d) :
    Wide.Rep (digits d S.k) 2 (difference w x z i) ((x-z) i) :=
  Wide.diff_eq h.cap h.bw h.xBox h.zBox i

theorem dim : (d:ℤ) ≤ IntMap.W (digits d S.k) := by
  unfold IntMap.W; exact_mod_cast (scale_base h.valid.hd h.valid.hk).dim_le
end Inputs

def gridNumerator := scale zExp (diff (var 230))
def measure := runScan.seq (bufCall gridNumerator (bank 220))
def measurement := scale (var 229 + var 1 + 1) (bank 220)
def baseline := scale zExp origin
def measureTime (d u : ℕ) := scanTime d + bufTime d u

def den0 (w : ℕ) (S : Setup d) (x z : Tuple d) :=
  Wide.scan (word w w) (difference w x z) (Wide.initial (word w w) (word w S.B) (word w S.R))

theorem measure_run (h : Inputs c m S N x z p l) :
    ∃ t, Run c measure m t (measureTime d (digits d S.k)) 1 ∧ Front m t 219 p ∧
      read5 measurement t = Wide.dist (word w w) (word w S.B) (word w S.R)
        (digits d S.k) S.oracle (difference w x z) := by
  let u := digits d S.k
  let y := den0 w S x z
  let a := fun i => Wide.scale (Wide.factor (word w w) u 32) (difference w x z i)
  have r := h.ready
  obtain ⟨s,hs,hk,he⟩ := scan_run c m r.dim r.dfit r.pos
  rw [rawScale,h.delta_read,r.width,h.exp,h.radius] at he
  have ok : Wide.ValidCall c.a c.b (fun i => Wide.quotient (word w w) (a i) y (32*u)) := by
    rw [h.oracle,r.prec]
    exact (Wide.distance h.cap h.valid.ha h.dim h.rep h.bw
      (Wide.radius_bound h.valid.hd h.valid.hk) h.valid.pos).1
  have hr (i : Fin d) (t : Store w) (ht : Front s t 230 p) (hi : t.loc 230 = word w i.val) :
      read5 gridNumerator t = a i ∧ read5 (bank 220) t = y := by
    have hg := h.frame ((hk.front p).trans ht (by decide) le_rfl) (by decide) h.le
    refine ⟨?_,(ht.bank (by decide) (by decide)).trans he⟩
    rw [gridNumerator,read_scale,zExp,factor_eval t _ _ _ (show (var 7).eval t = word w u from hg.ready.scale),
        var_eval,hg.ready.width,diff_eq (Keep.refl t 62) (i := i) (e := var 230) hi,hg.delta_read]
  obtain ⟨t,ht,hf,hv⟩ := buffer_run (r.frame (hk.front p) (by decide))
    (a := gridNumerator) (b := bank 220) (by decide) a (fun _ => y) hr ok
  have g := (hk.front p).trans hf (by decide) le_rfl
  refine ⟨_,hs.seq ht,g,?_⟩
  rw [measurement,read_scale,add_eval,add_eval,var_eval,var_eval,hv,h.oracle,g.loc _ (by decide),r.dim,
    hf.bank (by decide) (by decide),he]
  rfl

theorem baseline_eq (h : Inputs c m S N x z p l) :
    read5 baseline m = Wide.anchor (word w w) (word w S.B) (word w S.R) (digits d S.k) := by
  rw [baseline,read_scale,zExp,factor_eval m _ _ _ (show (var 7).eval m = _ from h.ready.scale),
    origin,start_read,var_eval,var_eval,var_eval,h.ready.width,h.exp,h.radius]; rfl


def checkExp := sign (var 4) (scale (var 63) baseline - measurement) 1 0
def check := measure.seq (assign 64 checkExp)
def normal5 := choose5 (var 4) (baseline-measurement) baseline measurement
def normalization := measure.seq (five 65 normal5)

theorem check_run (h : Inputs c m S N x z p l) {a : ℕ} (ha : m.loc 63 = word w a) (ha' : a ≤ 5) :
    ∃ t, Run c check m t (measureTime d (digits d S.k)+1) 1 ∧ Front m t 64 p ∧
      (t.loc 64 ≠ 0 ↔ S.dist x z ≤ a*(S.R:ℝ)) := by
  obtain ⟨s,hs,hg,he⟩ := measure_run h
  have h' := h.frame hg (by decide) h.le
  have ht := Run.assign c s 64 checkExp (by decide)
  refine ⟨_,hs.seq ht,(hg.mono (by decide : 64 ≤ 219) le_rfl).save 64 _ (by decide),?_⟩
  rw [Store.here,checkExp,sign_eval,read_sub,he,read_scale,baseline_eq h',var_eval,h'.ready.width,
    var_eval,hg.loc _ (by decide),ha]
  apply (flag_true h.ready.pos _).trans
  exact Wide.test_eq h.cap h.valid.ha h.dim h.rep h.bw
    (Wide.radius_bound h.valid.hd h.valid.hk) h.valid.pos ha'

theorem normalize_run (h : Inputs c m S N x z p l) :
    ∃ t, Run c normalization m t (measureTime d (digits d S.k)+5) 1 ∧ Front m t 65 p ∧
      read5 (bank 65) t = Wide.normal (word w w) (word w S.B) (word w S.R)
        (digits d S.k) S.oracle (difference w x z) := by
  obtain ⟨s,hs,hg,he⟩ := measure_run h
  have hr (t : Store w) (ht : Except5 s t 65) :
      read5 normal5 t = Wide.normal (word w w) (word w S.B) (word w S.R)
        (digits d S.k) S.oracle (difference w x z) := by
    have h' := h.frame ((hg.mono (by decide : 65 ≤ 219) le_rfl).keep ht.toKeep le_rfl) (by decide) h.le
    have hm : read5 measurement t = read5 measurement s := by
      have hx : read5 (bank 220) t = read5 (bank 220) s :=
        funext fun i => ht.high (slot 220 i) (by rw [slot_val (by decide)]; omega)
      rw [measurement,read_scale,read_scale,hx,add_eval,add_eval,var_eval,var_eval,
        ht.high _ (by decide),ht.loc _ (by decide)]
      rfl
    rw [normal5,read_choose,read_sub,baseline_eq h',hm,he,var_eval,h'.ready.width]; rfl
  obtain ⟨t,ht,hk,hv⟩ := five_write c s 65 normal5 _ (by decide) (by intro i; fin_cases i <;> decide) hr
  exact ⟨_,hs.seq ht,(hg.mono (by decide : 65 ≤ 219) le_rfl).keep hk le_rfl,hv⟩

end NormANN.Asm
