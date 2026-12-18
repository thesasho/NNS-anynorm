import NormANN.Job
namespace NormANN.Asm
open WordRam Exp
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

def blockSpan (d k : ℕ) := trialCap k * drawSpan d k
def childRand := var 23 + var 10*(1+var 11)
def sizeExp := mux .eq (var 34) 0 1 (4*var 34 - 1)
def leftExp := var 17 + (3+var 11)
def rightExp := leftExp + (3+var 11)*sizeExp
def parentFields := [var 32,var 33,rightExp]
def leftFields := [var 21,var 20,var 34,childRand,rightExp]
def rightFields := [var 21+var 34,var 20+var 34,var 35,childRand,var 24]
def putFork := (depositHere parentFields).seq ((deposit leftExp 0 leftFields).seq
  ((deposit rightExp 0 rightFields).seq (assign 17 leftExp)))

def clean : Exp → Bool
  | .lit _ | .var _ => true
  | .inv x => clean x
  | .get _ => false
  | .op _ x y => clean x && clean y
  | .mux _ x y a b => clean x && clean y && clean a && clean b

theorem pure_of_clean {x : Exp} (h : clean x = true) : Pure x := by
  intro w m t he
  induction x <;> simp only [clean,Bool.and_eq_true] at h <;> simp only [eval,he] <;> grind

def ValidFields (base : Exp) (xs : List Exp) :=
  (decide (base.depth ≤ 14 ∧ base.cost+2 ≤ 2^30) && clean base &&
    xs.all (fun x => decide x.Small && clean x)) = true

instance (base : Exp) (xs : List Exp) : Decidable (ValidFields base xs) := by
  unfold ValidFields; infer_instance

theorem fields_run (c : Context d w) (m t : Store w) (base : Exp) (xs : List Exp)
    (hf : ValidFields base xs) (ht : t.loc = m.loc)
    (ha : base.eval m = word w a) (hx : xs.map (Exp.eval m) = data)
    (lo : c.protectedWords ≤ a) (hi : a+data.length ≤ c.top) :
    ∃ v, Steps c (deposit base 0 xs) t v data.length ∧ Deposited t v a data := by
  simp only [ValidFields,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hf
  obtain ⟨⟨⟨hb,hc⟩,hp⟩,he⟩ := hf
  have hs (x) (h : x ∈ xs) : Storable x := ⟨(he x h).1,pure_of_clean (he x h).2⟩
  have eq : xs.map (Exp.eval t) = data :=
    (List.map_congr_left (fun x h => (hs x h).2 m t ht)).trans hx
  rw [← eq,List.length_map] at hi
  obtain ⟨v,hr,hv⟩ := deposit_run c t base xs ⟨hb,hc,pure_of_clean hp⟩ hs
    ((pure_of_clean hp m t ht).trans ha) (off := 0) lo hi
  rw [eq,add_zero] at hv
  have hl := congrArg List.length eq
  rw [List.length_map] at hl
  rw [hl] at hr
  exact ⟨_,hr,hv⟩

def header (w : ℕ) {S : Setup d} (r : S.Rule n) (right : ℕ) :=
  [word w (ruleTag r),word w (ruleId r).val,word w right]

variable {c : Context d w} {m t : Store w} {S : Setup d} {N : John d} {P : Fin n → Tuple d}
  {X : Group n} {r : S.Rule n}

theorem stride_eval (h : Builder c m S N P) : (3+var 11).eval m = word w (stride d S.k) := by
  rw [add_eval,nat_eval,var_eval,h.size,word_add]; rfl

theorem size_eval (h : Builder c m S N P) (hs : m.loc 34 = word w l) (hl : l ≤ n) :
    sizeExp.eval m = word w (quota l) := by
  have hf := h.fitN
  rw [sizeExp,mux_eq,var_eval,hs,zero_eq,sub_eval,mul_eval,nat_eval m 4,var_eval,hs,word_mul]
  by_cases e : l = 0
  · subst l; rw [if_pos (show word w 0 = 0 by rfl)]; rfl
  · rw [if_neg (word_ne (by omega) (by omega)),nat_eval,
      word_sub (4*l) 1 (by omega) (by omega),quota,if_neg e]

theorem fork_values (h : Task c m S N P X a src dst)
    (sp : SplitData m S P X a dst r) (hj : m.loc 23 = word w j) (hn : m.loc 24 = word w next) :
    let l := (S.child P X r false).card
    let s := (S.child P X r true).card
    let y := a+stride d S.k
    let z := y+capacity d S.k l
    let q := j+blockSpan d S.k
    leftExp.eval m = word w y ∧ rightExp.eval m = word w z ∧
    parentFields.map (Exp.eval m) = header w r z ∧
    leftFields.map (Exp.eval m) = job w dst src l q z ∧
    rightFields.map (Exp.eval m) = job w (dst+l) (src+l) s q next := by
  let l := (S.child P X r false).card
  have hl : l ≤ n := by unfold l; simpa using Finset.card_le_univ (S.child P X r false)
  have hy : leftExp.eval m = word w (a+stride d S.k) := by
    rw [leftExp,add_eval,var_eval,h.root,stride_eval h.toBuilder,word_add]
  have hz : rightExp.eval m = word w (a+stride d S.k+capacity d S.k l) := by
    rw [rightExp,add_eval,hy,mul_eval,stride_eval h.toBuilder,size_eval h.toBuilder sp.left hl,
      word_mul,word_add]; rfl
  have hq : childRand.eval m = word w (j+blockSpan d S.k) := by
    rw [childRand,add_eval,var_eval,hj,mul_eval,var_eval,h.trials,add_eval,nat_eval,var_eval,h.size,
      word_add,word_mul,word_add]; rfl
  refine ⟨hy,hz,?_,?_,?_⟩ <;>
    simp only [parentFields,leftFields,rightFields,List.map_cons,List.map_nil,hz,hq,
      add_eval,var_eval,h.first,h.second,sp.left,sp.right,sp.tag,sp.id,hn,word_add] <;> rfl

end NormANN.Asm
