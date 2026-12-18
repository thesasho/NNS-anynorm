import NormANN.Builder
namespace NormANN.Asm
open WordRam Exp
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def prepJudge := (assign 60 (4*var 1*get (var 45))).seq ((assign 61 (4*var 1*var 33)).seq
  ((assign 62 (var 17+3)).seq (assign 63 3)))
def judgeCode (cut : Bool) := prepJudge.seq (if cut then paint else check)
def want (side : Bool) := if side then var 64 else mux .eq (var 64) 0 1 0
def judgeTime (d k : ℕ) := 4+paintTime d (digits d k)

variable {m t : Store w} {c : Context d w} {S : Setup d} {N : John d}
  {P : Fin n → Tuple d} {i z : Fin n} {ω : S.Coins} {hw : 10*digits d S.k ≤ w}

theorem prep_judge (h : Builder c m S N P) (ha : m.loc 17 = word w a) (hz : m.loc 33 = word w z.val)
    (hp : m.loc 45 = word w r) (hr : r < arena n d S.k) (hi : m.data r = word w i.val) :
    let b := arena n d S.k
    ∃ t, Steps c prepJudge m t 4 ∧ Keep m t 60 ∧
      Inputs c t S N (P i) (P z) (b+3*d) b ∧ t.loc 62 = word w (a+3) ∧ t.loc 63 = word w 3 := by
  let s := m.set 60 (word w (4*d*i.val))
  let t := s.set 61 (word w (4*d*z.val))
  let u := t.set 62 (word w (a+3))
  let v := u.set 63 (word w 3)
  have hs : Keep m s 60 := Keep.set m 60 _ (by decide)
  have ht : Keep m t 60 := hs.save 61 _ (by decide)
  have hv : Keep m v 60 := (ht.save 62 _ (by decide)).save 63 _ (by decide)
  have h1 := Run.set c m 60 (4*var 1*get (var 45)) (word w (4*d*i.val)) (by decide) (by
    rw [mul_eval,mul_eval,nat_eval,var_eval,h.ready.dim,get_eval,var_eval,hp,
      word_toNat_of_lt (hr.trans h.end_fit),hi,word_mul,word_mul])
  have h2 := Run.set c s 61 (4*var 1*var 33) (word w (4*d*z.val)) (by decide) (by
    rw [mul_eval,mul_eval,nat_eval,var_eval,hs.loc _ (by decide),h.ready.dim,var_eval,hs.loc _ (by decide),
      hz,word_mul,word_mul])
  have h3 := Run.set c t 62 (var 17+3) (word w (a+3)) (by decide)
    (by rw [add_eval,var_eval,ht.loc _ (by decide),ha,nat_eval,word_add])
  have h4 := Run.set c u 63 3 (word w 3) (by decide) rfl
  have run := h1.seq (h2.seq (h3.seq h4))
  have g := h.toKernel.frame (hv.front (arena n d S.k)) (by decide) le_rfl
  refine ⟨_,run.steps,hv,g.inputs (h.box i) ⟨_,?_,g.point_end i,g.data i⟩ z ?_,?_,Store.here ..⟩
  · rw [Store.other _ 63 60 _ (by decide),Store.other _ 62 60 _ (by decide),Store.other _ 61 60 _ (by decide),Store.here]
  · rw [Store.other _ 63 61 _ (by decide),Store.other _ 62 61 _ (by decide),Store.here]
  · rw [Store.other _ 63 62 _ (by decide),Store.here]

theorem want_eval (m : Store w) (hw : 0 < w) (p : Bool) (he : m.loc 64 ≠ 0 ↔ p)
    (b : Bool) : (want b).eval m ≠ 0 ↔ p = b := by
  have h1 : word w 1 ≠ 0 := word_ne (by decide) (one_lt_pow₀ (by decide) hw.ne')
  cases b
  · rw [want,if_neg (by decide),mux_eq,zero_eq,nat_eval,var_eval]
    split <;> grind
  · exact he

noncomputable def judgePred (S : Setup d) (P : Fin n → Tuple d) (z : Fin n) (ω : S.Coins)
    (cut side : Bool) (i : Fin n) :=
  decide ((if cut then S.paint (P z) ω (P i) else decide (S.remove (P z) (P i))) = side)

theorem judge_ok (h : Builder c m S N P) (ha : m.loc 17 = word w a) (hz : m.loc 33 = word w z.val)
    (hb : a+stride d S.k ≤ retained n d S.k)
    (seed : (S.sampleCodec hw).read m.data (a+3) = ω)
    (lo : retained n d S.k ≤ dst) (len : ℕ) (cut side : Bool) :
    Judge c m (arena n d S.k) dst len (judgeCode cut) (want side)
      (judgePred S P z ω cut side) (judgeTime d S.k) := by
  intro t g i r hr hp hi
  have hf := g.front h.reserve (by intro j hj; unfold span; omega)
  have ht := h.frame g (by decide) (by
    have : 4*d*n ≤ retained n d S.k := Nat.le_add_right ..
    intro j hj; unfold span; omega)
  obtain ⟨s,hs,hk,hv,h62,h63⟩ := prep_judge ht ((g.loc _ (by decide)).trans ha)
    ((g.loc _ (by decide)).trans hz) hp hr hi
  cases cut with
  | false =>
    obtain ⟨v,hh,hg,he⟩ := check_run hv h63 (by decide)
    have hey : v.loc 64 ≠ 0 ↔ decide (S.remove (P z) (P i)) = true := by
      simpa only [decide_eq_true_eq,Setup.remove,Nat.cast_ofNat] using he
    have run := hs.seq hh.steps
    refine ⟨_,run.weaken (Nat.add_le_add_left h.check_bound _),
      ((hk.front _).trans hg (by decide) (Nat.le_add_right ..)).mono (by decide) le_rfl,?_⟩
    rw [judgePred,decide_eq_true_eq]; exact want_eval v h.ready.pos _ hey side
  | true =>
    have bound : a+3+sampleWords d S.k ≤ retained n d S.k := by unfold stride at hb; omega
    have hd : Seeded s S (arena n d S.k) ω := by
      refine ⟨a+3,h62,bound.trans h.reserve,hw,?_⟩
      rw [hk.data]; exact (read_frame _ (fun j _ hj => hf.data _ (by omega))).trans seed
    obtain ⟨v,hh,hg,he⟩ := paint_run hv h.lo hd ((hk.loc _ (by decide)).trans ht.level) h.fit
    have run := hs.seq hh.steps
    refine ⟨_,run,((hk.front _).trans hg (by decide) le_rfl).mono (by decide) le_rfl,?_⟩
    rw [judgePred,decide_eq_true_eq]; exact want_eval v h.ready.pos _ he side

end NormANN.Asm
