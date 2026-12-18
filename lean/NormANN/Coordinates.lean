import NormANN.Divide
namespace NormANN.Asm
open WordRam Exp
set_option maxRecDepth 4096
namespace Exp
def split5 (width a b c : Exp) : Five :=
  let k := op .shr width 1
  let r := pow width k
  let e := pow width (width%2)
  ![a%r,op .shr a k,e*(b%r),e*op .shr b k,e*e*c]

def coef (addr i : Exp) (j : Fin 4) := get (addr+4*i+lit j.val)
def point (width addr i : Exp) : Five :=
  let a := coef addr i
  let x := split5 width (a 1) (a 2) (a 3)
  fun j => mux .eq (a 0) 0 (x j) (-x j)

def start5 (width B R : Exp) :=
  scale R (split5 width (pow width B) (mux .eq B width 1 0) 0)

theorem split5_read (m : Store w) (z a b c : Exp) :
    read5 (split5 z a b c) m = Wide.splitWord (z.eval m) (a.eval m) (b.eval m) (c.eval m) := by
  funext i
  fin_cases i <;> rfl

theorem point_read (m : Store w) (width addr i : Exp) {a : Fin 4 → Word w}
    (ha : ∀ j, (coef addr i j).eval m = a j) :
    read5 (point width addr i) m = Wide.input (width.eval m) a := by
  let f := coef addr i
  let x := split5 width (f 1) (f 2) (f 3)
  have hx : read5 x m = Wide.splitWord (width.eval m) (a 1) (a 2) (a 3) := by
    unfold x f; rw [split5_read,ha,ha,ha]
  have he : Comparison.eq.test ((f 0).eval m) ((0:Exp).eval m) = true ↔ (a 0).toNat = 0 := by
    change (((f 0).eval m == (0:Word w)) = true) ↔ _
    rw [beq_iff_eq,ha]
    exact ⟨fun e => by rw [e]; rfl, fun eq => BitVec.eq_of_toNat_eq eq⟩
  funext j
  change (if Comparison.eq.test ((f 0).eval m) ((0:Exp).eval m) then (x j).eval m
    else (-x j).eval m) = _
  simp only [he,neg_eval,Wide.input,← hx]
  split <;> rfl

theorem start_read (m : Store w) (width B R : Exp) :
    read5 (start5 width B R) m = Wide.initial (width.eval m) (B.eval m) (R.eval m) := by
  rw [start5,read_scale,split5_read,pow_eval]
  simp only [eval,Comparison.test,beq_iff_eq]
  rfl

end Exp

def slot (k : ℕ) (i : Fin 5) : Slot := ⟨(k+i.val)%256,Nat.mod_lt _ (by decide)⟩
def bank (k : ℕ) : Five := fun i => var (slot k i)
def five (k : ℕ) (x : Five) :=
  (assign (slot k 0) (x 0)).seq ((assign (slot k 1) (x 1)).seq
    ((assign (slot k 2) (x 2)).seq ((assign (slot k 3) (x 3)).seq (assign (slot k 4) (x 4)))))

theorem slot_val (hk : k+5 ≤ 256) (i : Fin 5) : (slot k i).val = k+i.val :=
  Nat.mod_eq_of_lt (by omega)

theorem bank_eq {m t : Store w} (h : Keep m t n) (hk : k+5 ≤ n) (hn : n ≤ 256) :
    read5 (bank k) t = read5 (bank k) m := by
  funext i; exact h.loc (slot k i) (by rw [slot_val (by omega)]; omega)

structure Except5 (m t : Store w) (k : ℕ) : Prop extends Keep m t k where
  high : ∀ i : Slot, k+5 ≤ i.val → t.loc i = m.loc i

theorem Except5.set {m t : Store w} (h : Except5 m t k) (hk : k+5 ≤ 256)
    (i : Fin 5) (x : Word w) : Except5 m (t.set (slot k i) x) k := by
  refine ⟨h.toKeep.save _ _ (by rw [slot_val hk]; omega),?_⟩
  intro j hj
  rw [Store.other _ _ _ _ (show j ≠ slot k i from fun e => by
    subst j; rw [slot_val hk] at hj; omega),h.high _ hj]

theorem five_write (c : Context d w) (m : Store w) (k : ℕ) (x : Five) (v : Wide.Digits w)
    (hk : k+5 ≤ 256) (hx : ∀ i, (x i).Small) (he : ∀ t, Except5 m t k → read5 x t = v) :
    ∃ t, Run c (five k x) m t 5 ∧ Keep m t k ∧ read5 (bank k) t = v := by
  have init : Except5 m m k := ⟨Keep.refl m k,fun _ _ => rfl⟩
  have h (t : Store w) (ht : Except5 m t k) (i : Fin 5) :=
    Run.set c t (slot k i) (x i) (v i) (hx i) (congrFun (he t ht) i)
  let s0 := m.set (slot k 0) (v 0)
  let s1 := s0.set (slot k 1) (v 1)
  let s2 := s1.set (slot k 2) (v 2)
  let s3 := s2.set (slot k 3) (v 3)
  let s4 := s3.set (slot k 4) (v 4)
  have h0 := init.set hk 0 (v 0)
  have h1 := h0.set hk 1 (v 1)
  have h2 := h1.set hk 2 (v 2)
  have h3 := h2.set hk 3 (v 3)
  have h4 := h3.set hk 4 (v 4)
  have hr := (h m init 0).seq ((h s0 h0 1).seq ((h s1 h1 2).seq ((h s2 h2 3).seq (h s3 h3 4))))
  refine ⟨s4,hr,h4.toKeep,?_⟩
  have inj : Function.Injective (slot k) := by
    intro i j eq; have hv := congrArg Fin.val eq
    rw [slot_val hk,slot_val hk] at hv
    exact Fin.ext (Nat.add_left_cancel hv)
  funext i
  change s4.loc (slot k i) = _
  fin_cases i <;> simp [s4,s3,s2,s1,s0,Store.set,update,inj.eq_iff]

theorem five_run (c : Context d w) (m : Store w) (k : ℕ) (x : Five) (v : Wide.Digits w)
    (hk : k+5 ≤ 256) (hx : ∀ i, (x i).Small) (he : ∀ t, Keep m t k → read5 x t = v) :
    ∃ t, Run c (five k x) m t 5 ∧ Keep m t k ∧ read5 (bank k) t = v :=
  five_write c m k x v hk hx (fun t h => he t h.toKeep)

end NormANN.Asm
