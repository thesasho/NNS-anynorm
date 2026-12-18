import NormANN.Counted
namespace NormANN.Asm
open WordRam Exp
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def origin := start5 (var 4) (var 3) (var 13)
def diff (i : Exp) : Five := point (var 4) (var 60) i - point (var 4) (var 61) i

def source (m : Store w) (j : Slot) (d : ℕ) :=
  fun i : Fin d => fun k : Fin 4 =>
    m.data (m.loc j + word w 4 * word w i.val + word w k.val).toNat

def delta (m : Store w) (d : ℕ) :=
  Wide.difference (m.loc 4) (source m 60 d) (source m 61 d)

theorem diff_eq {m t : Store w} (h : Keep m t 62) {e : Exp} {i : Fin d}
    (he : e.eval t = word w i.val) : read5 (diff e) t = delta m d i := by
  have hg (j : Slot) (hj : j.val < 62) :
      ∀ k, (coef (var j) e k).eval t = source m j d i k := by
    intro k
    rw [coef,get_eval,add_eval,add_eval,var_eval,h.loc _ hj,mul_eval,he,nat_eval,lit_eval,h.data]; rfl
  rw [diff,read_sub,point_read t _ _ _ (hg 60 (by decide)),
    point_read t _ _ _ (hg 61 (by decide)),var_eval,h.loc _ (by decide)]; rfl

def candidate := abs5 (var 4) (diff (var 219))
def retainOld := sign (var 4) (bank 220 - candidate) 1 0
def scanStep := branch retainOld .empty (five 220 candidate)
def runScan := (five 220 origin).seq (times 219 (var 1) scanStep)
def scanTime (d : ℕ) := 5 + duration d 6

theorem candidate_small (i : Fin 5) : (candidate i).Small := by fin_cases i <;> decide
theorem retain_small : retainOld.Small := by decide

def rawScale (m : Store w) (d : ℕ) :=
  Wide.scan (m.loc 4) (delta m d) (Wide.initial (m.loc 4) (m.loc 3) (m.loc 13))

variable {m : Store w}
theorem scan_run (c : Context d w) (m : Store w)
    (hd : m.loc 1 = word w d) (hd' : d < modulus w) (hw : 0 < w) :
    ∃ t, Run c runScan m t (scanTime d) ∧ Keep m t 219 ∧ read5 (bank 220) t = rawScale m d := by
  let f := fun v i => Wide.maxWord (m.loc 4) v (Wide.absWord (m.loc 4) (delta m d i))
  let z := Wide.initial (m.loc 4) (m.loc 3) (m.loc 13)
  let I := fun i (t : Store w) => Keep m t 219 ∧ read5 (bank 220) t = folded f z i
  have hw0 (t : Store w) (h : Keep m t 220) : read5 origin t = z := by
    rw [origin,start_read,var_eval,var_eval,var_eval,h.loc 4 (by decide),
      h.loc 3 (by decide),h.loc 13 (by decide)]
  obtain ⟨s,hs,hs',hsz⟩ := five_run c m 220 origin z (by decide) (by intro i; fin_cases i <;> decide) hw0
  have inc (t : Store w) (v : Word w) : read5 (bank 220) (t.set 219 v) = read5 (bank 220) t := by
    funext i
    exact Store.other t 219 (slot 220 i) v (by
      intro eq; have he := congrArg Fin.val eq; rw [slot_val (by decide)] at he
      change 220+i.val = 219 at he; omega)
  have init : I 0 (s.set 219 0) := ⟨(hs'.mono (by decide : 219 ≤ 220)).save 219 _ (by decide),
    by rw [inc,hsz,folded_zero]⟩
  have step (i : Fin d) (t : Store w) (ht : I i.val t) (he : t.loc 219 = word w i.val) :
      ∃ u, Run c scanStep t u 6 ∧ u.loc 219 = word w i.val ∧ I (i.val+1) (u.set 219 (word w (i.val+1))) := by
    let a := folded f z i.val
    let b := Wide.absWord (m.loc 4) (delta m d i)
    have hv (u : Store w) (hu : Keep t u 220) : read5 candidate u = b := by
      have hs'' := ht.1.trans hu (by decide)
      rw [candidate,read_abs,var_eval,hs''.loc _ (by decide),
        diff_eq (hs''.mono (by decide)) (e := var 219) (i := i)
          (by rw [var_eval,hu.loc _ (by decide),he])]
    have hr : retainOld.eval t = flag w (Wide.signTest (m.loc 4) (a-b)) := by
      rw [retainOld,sign_eval,read_sub,ht.2,hv t (.refl ..),var_eval,ht.1.loc _ (by decide)]
      rfl
    have hfinish (u : Store w) (hu : Keep t u 220)
        (h : read5 (bank 220) u = Wide.maxWord (m.loc 4) a b) :
        u.loc 219 = word w i.val ∧ I (i.val+1) (u.set 219 (word w (i.val+1))) :=
      ⟨(hu.loc _ (by decide)).trans he, (ht.1.trans hu (by decide)).save 219 _ (by decide),
        by rw [inc,h,folded_step]⟩
    by_cases hb : Wide.signTest (m.loc 4) (a-b)
    · have hn : retainOld.eval t ≠ 0 := by rw [hr,flag_true hw]; exact hb
      have h1 := Run.yes (b := five 220 candidate) retain_small hn (Run.empty c t)
      exact ⟨t,h1.weaken (by decide),hfinish _ (.refl ..) (by rw [Wide.maxWord,if_pos hb]; exact ht.2)⟩
    · have hn : retainOld.eval t = 0 := by rw [hr,flag,if_neg hb]
      obtain ⟨u,hu,hk,hg⟩ := five_run c t 220 candidate b (by decide) candidate_small hv
      have hu' := Run.no (a := .empty) retain_small hn hu
      exact ⟨u,hu',hfinish u hk (by rw [Wide.maxWord,if_neg hb]; exact hg)⟩
  obtain ⟨v,hv,hk,hb⟩ := Run.times c s d 6 0 219 (var 1) scanStep hd' (by decide) I init
    (fun _ _ h => (h.1.loc 1 (by decide)).trans hd) step
  rw [mul_zero] at hv
  rw [folded_all] at hb
  exact ⟨v,hs.seq hv,hk,hb⟩

end NormANN.Asm
