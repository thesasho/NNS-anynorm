import NormANN.ScaleCode
namespace NormANN.Asm
open WordRam Exp Wide
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def markExp (x j : Exp) :=
  let q := 16*fac 29
  let square := q*q
  let a := 8*square
  let lhs := fac 4 * (x * nonneg (var 4) x x (-x) + a) + a
  let rhs := (j+1) * (16*square)
  nonneg (var 4) (lhs-rhs) (-1) 1

def threshold := get (var 77 + var 99) % fac 4
def average := mux .eq (var 92) 0 0 (get (var 72 + var 99))
def marked := var 100 * markExp average threshold
def forZero := var 101 * markExp 0 threshold
def markStep := (assign 100 marked).seq (assign 101 forZero)
def markInit := (assign 100 1).seq (assign 101 1)
def marks := markInit.seq (times 99 (var 1) markStep)

theorem mark_eval (m : Store w) (h : Ready c m u p) (x j : Exp) :
    (markExp x j).eval m = mark (word w w) u (x.eval m) (j.eval m) := by
  simp only [markExp,nonneg_eval,sub_eval,mul_eval,add_eval,neg_eval,h.fac,var_eval,h.width]
  rfl

abbrev Thresholds (d u : ℕ) := Fin d → Fin ((2^u)^4)
def ThresholdAt (m : Store w) (a : ℕ) (r : Thresholds d u) :=
  ∀ i, (m.data (a+i.val)).toNat % ((2^u)^4) = (r i).val
def signs (w : ℕ) (r : Thresholds d u) (y : SmallVec w d) :=
  fun i => mark (word w w) u (y i) (word w (r i).val)

variable {m t : Store w} {c : Context d w} {r : Thresholds d u} {o : Option (SmallVec w d)}

theorem ThresholdAt.frame (h : ThresholdAt m a r) (g : Front m t k p) (ha : a+d ≤ p) :
    ThresholdAt t a r := by intro i; rw [g.data _ (by omega)]; exact h i

theorem threshold_eval (h : Ready c m u p) (hc : Cap w u) (i : Fin d) (hi : m.loc 99 = word w i.val)
    (ht : ThresholdAt m a r) (hp : m.loc 77 = word w a) (ha : a+d ≤ p) :
    threshold.eval m = word w (r i).val := by
  obtain ⟨hv,hf⟩ := cap_power hc (by decide : 4 ≤ 32)
  rw [threshold,mod_eval,read_ptr m hp hi (by have := h.fit; omega),h.fac,hv,unsignedMod,
    word_toNat_of_lt hf,ht]

theorem average_eval (h : Ready c m u (b+3*d)) (hl : Layout c m b)
    (i : Fin d) (hi : m.loc 99 = word w i.val) (hs : solved m b o) :
    average.eval m = o.getD 0 i := by
  have he : average.eval m = if m.loc 92 = 0 then 0 else (get (var 72+var 99)).eval m := by
    simp only [average,eval,Comparison.test,beq_iff_eq]; rfl
  rw [he,read_ptr m hl.acc hi (by have := h.fit; omega)]
  cases o with
  | none => rw [if_pos (show m.loc 92 = 0 from hs)]; rfl
  | some x => rw [if_neg hs.1,hs.2]; rfl

def partialProduct (f : Fin n → Word w) (i : ℕ) := folded (fun z j => z*f j) 1 i

theorem product_fold (f : Fin n → Word w) (z : Word w) :
    (List.finRange n).foldl (fun a i => a*f i) z = z*product f := by
  induction n generalizing z with
  | zero => simp [product]
  | succ n ih =>
    rw [List.finRange_succ,List.foldl_cons,List.foldl_map,product]
    exact (ih (fun i => f i.succ) _).trans (BitVec.mul_assoc ..)

theorem full_product (f : Fin n → Word w) : partialProduct f n = product f := by
  rw [partialProduct,folded_all,product_fold]; simp

theorem partial_step (f : Fin n → Word w) (i : Fin n) :
    partialProduct f (i.val+1) = partialProduct f i.val * f i :=
  folded_step (fun a j => a*f j) 1 i

theorem solved_keep (h : solved m b o) (ht : Keep m t 99) : solved t b o := by
  cases o with
  | none => exact (ht.loc 92 (by decide)).trans h
  | some v =>
    refine ⟨by rw [ht.loc _ (by decide)]; exact h.1,?_⟩
    intro i; rw [ht.data]; exact h.2 i

theorem marks_run (h : Ready c m u (b+3*d)) (hc : Cap w u) (hl : Layout c m b)
    (hs : solved m b o) (ht : ThresholdAt m a r) (hp : m.loc 77 = word w a) (ha : a+d ≤ b) :
    ∃ t, Run c marks m t (2+duration d 2) ∧ Keep m t 99 ∧
      t.loc 100 = product (signs w r (o.getD 0)) ∧ t.loc 101 = product (signs w r 0) := by
  let f := signs w r (o.getD 0)
  let g := signs w r 0
  let I := fun i (t : Store w) => Keep m t 99 ∧ t.loc 100 = partialProduct f i ∧ t.loc 101 = partialProduct g i
  let s := (m.set 100 1).set 101 1
  have h1 := Run.set c m 100 1 1 (by decide) rfl
  have h2 := Run.set c (m.set 100 1) 101 1 1 (by decide) rfl
  have hk : Keep m s 99 := (Keep.set m 100 1 (by decide : 99 ≤ (100:Slot).val)).save 101 _ (by decide)
  have init : I 0 (s.set 99 0) := by
    refine ⟨hk.save 99 0 (by decide),?_,?_⟩
    · unfold s; rw [Store.other _ 99 100 _ (by decide),Store.other _ 101 100 _ (by decide),Store.here]; rfl
    · unfold s; rw [Store.other _ 99 101 _ (by decide),Store.here]; rfl
  have step (i : Fin d) (t : Store w) (hv : I i.val t) (hi : t.loc 99 = word w i.val) :
      ∃ v, Run c markStep t v 2 ∧ v.loc 99 = word w i.val ∧ I (i.val+1) (v.set 99 (word w (i.val+1))) := by
    have th (l : Store w) (hg : Keep m l 99) (he : l.loc 99 = word w i.val) :
        threshold.eval l = word w (r i).val :=
      threshold_eval (h.frame (hg.front b) (by decide)) hc i he
        (ht.frame (hg.front b) ha) ((hg.loc _ (by decide)).trans hp) (by omega)
    have hr := h.frame (hv.1.front b) (by decide)
    have hy := average_eval hr (hl.frame (hv.1.front b) (by decide)) i hi (solved_keep hs hv.1)
    have e1 : marked.eval t = partialProduct f (i.val+1) := by
      rw [marked,mul_eval,var_eval,hv.2.1,mark_eval t hr,th t hv.1 hi,hy,partial_step]
      rfl
    let l := t.set 100 (partialProduct f (i.val+1))
    have hg : Keep m l 99 := hv.1.save 100 _ (by decide)
    have hj : l.loc 99 = word w i.val := (Store.other _ 100 99 _ (by decide)).trans hi
    have e2 : forZero.eval l = partialProduct g (i.val+1) := by
      rw [forZero,mul_eval,var_eval,show l.loc 101 = _ from Store.other t 100 101 _ (by decide),
        hv.2.2,mark_eval l (h.frame (hg.front b) (by decide)),th l hg hj,partial_step]
      rfl
    have run := (Run.set c t 100 marked _ (by decide) e1).seq (Run.set c l 101 forZero _ (by decide) e2)
    refine ⟨_,run,(Store.other _ 101 99 _ (by decide)).trans hj,
      (hg.save 101 _ (by decide)).save 99 _ (by decide),?_,?_⟩
    · rw [Store.other _ 99 100 _ (by decide),Store.other _ 101 100 _ (by decide)]; exact Store.here ..
    · rw [Store.other _ 99 101 _ (by decide),Store.here]
  obtain ⟨t,hr,hg,he,hz⟩ := Run.times c s d 2 0 99 (var 1) markStep
    h.dfit (by decide) I init (fun _ _ hv => (hv.1.loc 1 (by decide)).trans h.dim) step
  rw [mul_zero] at hr
  rw [full_product] at he hz
  exact ⟨_,(h1.seq h2).seq hr,hg,he,hz⟩

end NormANN.Asm
