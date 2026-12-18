import NormANN.Placed
namespace NormANN.Asm
open WordRam Exp
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

structure Kernel (c : Context d w) (m : Store w) (S : Setup d) (N : John d)
    (P : Fin n → Tuple d) (b : ℕ) : Prop where
  ready : Ready c m (digits d S.k) (b+3*d)
  valid : S.Valid N
  cap : Wide.Cap w (digits d S.k)
  oracle : c.a = S.oracle
  exp : m.loc 3 = word w S.B
  radius : m.loc 13 = word w S.R
  bw : S.B ≤ w
  box : ∀ i, InBox (2*S.B) (P i)
  data : ∀ i, Image m (4*d*i.val) (P i)
  lo : c.protectedWords ≤ b
  keep : m.loc 5 = word w (retained n d S.k)
  reserve : retained n d S.k ≤ b
  level : m.loc 6 = word w (levels d)
  size : m.loc 11 = word w (sampleWords d S.k)
  fit : levels d < modulus w

def edge (S : Setup d) (n : ℕ) := retained n d S.k + 4*d
structure Query (c : Context d w) (m : Store w) (S : Setup d) (N : John d)
    (P : Fin n → Tuple d) (q : Tuple d) : Prop extends Kernel c m S N P (edge S n) where
  qbox : InBox (2*S.B) q
  atQ : Image m (retained n d S.k) q

variable {m t : Store w} {c : Context d w} {S : Setup d} {N : John d}
  {P : Fin n → Tuple d} {q : Tuple d}

theorem Kernel.point_end (h : Kernel c m S N P b) (i : Fin n) : 4*d*i.val+4*d ≤ b := by
  have hl := Nat.mul_le_mul_left (4*d) i.isLt
  rw [Nat.mul_succ] at hl
  exact hl.trans ((Nat.le_add_right ..).trans h.reserve)

theorem Kernel.frame (h : Kernel c m S N P b) (g : Front m t k p) (hk : 15 ≤ k)
    (hp : b ≤ p) : Kernel c t S N P b :=
  ⟨h.ready.frame g hk,h.valid,h.cap,h.oracle,(g.loc 3 (by change 3 < k; omega)).trans h.exp,
    (g.loc 13 (by change 13 < k; omega)).trans h.radius,h.bw,h.box,
    fun i => (h.data i).frame g ((h.point_end i).trans hp),h.lo,
    (g.loc 5 (by change 5 < k; omega)).trans h.keep,h.reserve,
    (g.loc 6 (by change 6 < k; omega)).trans h.level,
    (g.loc 11 (by change 11 < k; omega)).trans h.size,h.fit⟩

theorem Query.frame (h : Query c m S N P q) (g : Front m t k (edge S n)) (hk : 15 ≤ k) :
    Query c t S N P q :=
  ⟨h.toKernel.frame g hk le_rfl,h.qbox,h.atQ.frame g le_rfl⟩

theorem Kernel.inputs (h : Kernel c m S N P b) {x : Tuple d} (hx : InBox (2*S.B) x)
    (atX : At m 60 x b) (i : Fin n) (hi : m.loc 61 = word w (4*d*i.val)) :
    Inputs c m S N x (P i) (b+3*d) b :=
  ⟨h.ready,h.valid,h.cap,h.oracle,h.exp,h.radius,h.bw,hx,h.box i,atX,
   ⟨_,hi,h.point_end i,h.data i⟩,Nat.le_add_right ..⟩

def tag := get (var 21)
def refId := get (var 21+1)
def leftChild := var 21 + (3+var 11)
def prepNode := (assign 60 (var 5)).seq ((assign 61 (4*var 1*refId)).seq
  ((assign 62 (var 21+3)).seq (assign 63 5)))

theorem Kernel.in_range (h : Kernel c m S N P b) : b < modulus w := by
  have := h.ready.fit; omega

theorem Query.id_read (h : Query c m S N P q) (ha : m.loc 21 = word w a) (hi : a+1 < retained n d S.k) :
    refId.eval m = m.data (a+1) := by
  have hl := h.toKernel.in_range
  unfold edge at hl
  rw [refId,get_eval,add_eval,var_eval,ha,nat_eval,word_add,word_toNat_of_lt (n := a+1) (by omega)]

theorem Query.tag_read (h : Query c m S N P q) (ha : m.loc 21 = word w a) (hi : a < retained n d S.k) :
    tag.eval m = m.data a := by
  rw [tag,get_eval,var_eval,ha,word_toNat_of_lt (hi.trans_le h.reserve |>.trans h.toKernel.in_range)]

theorem Query.left_read (h : Query c m S N P q) (ha : m.loc 21 = word w a) :
    leftChild.eval m = word w (a+stride d S.k) := by
  rw [leftChild,add_eval,var_eval,ha,add_eval,nat_eval,var_eval,h.size,word_add,word_add]; rfl

theorem prep_run (h : Query c m S N P q) (ha : m.loc 21 = word w a)
    (hi : a+1 < retained n d S.k) {i : Fin n} (hid : m.data (a+1) = word w i.val) :
    ∃ s, Steps c prepNode m s 4 ∧ Front m s 60 (edge S n) ∧
      Inputs c s S N q (P i) (edge S n+3*d) (edge S n) ∧
      s.loc 62 = word w (a+3) ∧ s.loc 63 = word w 5 := by
  let x := m.set 60 (word w (retained n d S.k))
  let y := x.set 61 (word w (4*d*i.val))
  let z := y.set 62 (word w (a+3))
  let t := z.set 63 (word w 5)
  have hx : Front m x 60 (edge S n) := (Keep.set m 60 _ (by decide : 60 ≤ (60:Slot).val)).front _
  have hy : Front m y 60 (edge S n) := hx.save 61 _ (by decide)
  have ht : Front m t 60 (edge S n) := (hy.save 62 _ (by decide)).save 63 _ (by decide)
  have h1 := Run.set c m 60 (var 5) (word w (retained n d S.k)) (by decide) h.keep
  have h' := h.frame hx (by decide)
  have h2 := Run.set c x 61 (4*var 1*refId) (word w (4*d*i.val)) (by decide) (by
    rw [mul_eval,mul_eval,nat_eval,var_eval,h'.ready.dim,h'.id_read ((hx.loc _ (by decide)).trans ha) hi,
      show x.data (a+1) = _ from hid,word_mul,word_mul])
  have h3 := Run.set c y 62 (var 21+3) (word w (a+3)) (by decide) (by
    rw [add_eval,var_eval,hy.loc _ (by decide),ha,nat_eval,word_add])
  have h4 := Run.set c z 63 5 (word w 5) (by decide) rfl
  have run := h1.seq (h2.seq (h3.seq h4))
  have g := h.frame ht (by decide)
  refine ⟨_,run.steps,ht,g.toKernel.inputs h.qbox ⟨_,?_,le_rfl,g.atQ⟩ i ?_,?_,Store.here ..⟩
  · rw [Store.other _ 63 60 _ (by decide),Store.other _ 62 60 _ (by decide),Store.other _ 61 60 _ (by decide),Store.here]
  · rw [Store.other _ 63 61 _ (by decide),Store.other _ 62 61 _ (by decide),Store.here]
  · rw [Store.other _ 63 62 _ (by decide),Store.here]

end NormANN.Asm
