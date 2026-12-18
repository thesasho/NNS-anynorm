import NormANN.Launch
namespace NormANN.Asm
open WordRam Exp
set_option maxRecDepth 4096

/-- The machine can preserve every bit of a sample. The unused high bits
    have no constraint. Slot 2 of a cut contains an absolute right address. -/
inductive Placed (mem : ℕ → Word w) (S : Setup d) (hw : 10*digits d S.k ≤ w) (limit : ℕ)
    (n : ℕ) : ℕ → S.Tree n → Prop where
  | fail {a k} (lo : 0 < a) (hi : a < limit) (tag : mem a = 0) : Placed mem S hw limit n a (.fail k)
  | leaf {a i} (lo : 0 < a) (hi : a+1 < limit) (tag : mem a = word w 1)
      (id : mem (a+1) = word w i.val) : Placed mem S hw limit n a (.leaf i)
  | center {a k i sub} (lo : 0 < a) (hi : a+1 < limit) (tag : mem a = word w 2)
      (id : mem (a+1) = word w i.val)
      (left : Placed mem S hw limit n (a+stride d S.k) (sub false)) :
      Placed mem S hw limit n a (.fork k (.center i) sub)
  | cut {a k i sub ω r} (lo : 0 < a) (hi : a+stride d S.k ≤ limit)
      (tag : mem a = word w 3) (id : mem (a+1) = word w i.val) (ptr : mem (a+2) = word w r)
      (seed : (S.sampleCodec hw).read mem (a+3) = ω) (order : a ≤ r)
      (left : Placed mem S hw limit n (a+stride d S.k) (sub false))
      (right : Placed mem S hw limit n r (sub true)) :
      Placed mem S hw limit n a (.fork k (.cut i ω) sub)

variable {S : Setup d} {hw : 10*digits d S.k ≤ w} {mem out : ℕ → Word w}
  {t : S.Tree n}

theorem read_frame (c : Codec w α n) (h : ∀ i, a ≤ i → i < a+n → out i = mem i) :
    c.read out a = c.read mem a := by
  unfold Codec.read
  rw [show (fun i : Fin n => out (a+i.val)) = fun i => mem (a+i.val) from
    funext fun i => h _ (by omega) (by omega)]

theorem Placed.frame (h : Placed mem S hw l n a t) (hl : l ≤ l')
    (he : ∀ i, a ≤ i → i < l → out i = mem i) : Placed out S hw l' n a t := by
  induction h with
  | fail lo hi tag => exact .fail lo (by omega) ((he _ le_rfl hi).trans tag)
  | leaf lo hi tag id =>
    exact .leaf lo (by omega) ((he _ le_rfl (by omega)).trans tag)
      ((he _ (by omega) hi).trans id)
  | center lo hi tag id _ ih =>
    exact .center lo (by omega) ((he _ le_rfl (by omega)).trans tag) ((he _ (by omega) hi).trans id)
      (ih fun i ha hb => he _ (by omega) hb)
  | cut lo hi tag id ptr seed ord _ _ il ir =>
    have hs : 3 ≤ stride d S.k := Nat.le_add_right _ _
    refine .cut lo (by omega) ((he _ le_rfl (by omega)).trans tag)
      ((he _ (by omega) (by omega)).trans id) ((he _ (by omega) (by omega)).trans ptr)
      ((read_frame _ ?_).trans seed) ord (il fun i ha hb => he _ (by omega) hb)
      (ir fun i ha hb => he _ (by omega) hb)
    intro i ha hb
    unfold stride at hi; exact he _ (by omega) (by omega)

def Indexed (mem : ℕ → Word w) (S : Setup d) (hw : 10*digits d S.k ≤ w)
    (P : Fin n → Tuple d) (idx : S.Index n) :=
  (∀ i j k, mem (4*d*i.val+4*j.val+k.val) = encoded w (P i j) k) ∧
  ∀ i, Placed mem S hw (retained n d S.k) n (root n d S.k i.val) (idx i)

theorem Indexed.frame {P : Fin n → Tuple d} {idx : S.Index n}
    (h : Indexed mem S hw P idx) (he : ∀ i, i < retained n d S.k → out i = mem i) :
    Indexed out S hw P idx := by
  refine ⟨fun i j k => (he _ ((id_location i j k).trans_le (Nat.le_add_right ..))).trans (h.1 i j k),
    fun i => (h.2 i).frame le_rfl (fun j _ hj => he _ hj)⟩

/-- When only the total instruction bound is needed, hide the separate
    call counter. Exec.charges still bounds it on the final run. -/
def Steps (c : Context d w) (b : Block) (m t : Store w) (time : ℕ) := ∃ r, Run c b m t time r

variable {c : Context d w} {x y z : Store w} {a b : Block} {e : Exp}
theorem Run.steps (h : Run c a x y k r) : Steps c a x y k := ⟨_,h⟩

namespace Steps

theorem seq (h : Steps c a x y k) (g : Steps c b y z l) : Steps c (a.seq b) x z (k+l) :=
  h.elim fun _ h => g.elim fun _ g => (h.seq g).steps

theorem weaken (h : Steps c a x y k) (le : k ≤ l) : Steps c a x y l :=
  h.elim fun _ h => (h.weaken le).steps

theorem yes (hx : e.Small) (he : e.eval x ≠ 0) (h : Steps c a x y k) :
    Steps c (branch e a b) x y (1+k) := h.elim fun _ h => (Run.yes hx he h).steps

theorem no (hx : e.Small) (he : e.eval x = 0) (h : Steps c b x y k) :
    Steps c (branch e a b) x y (1+k) := h.elim fun _ h => (Run.no hx he h).steps

theorem more (hx : e.Small) (he : e.eval x ≠ 0) (h : Steps c a x y k)
    (g : Steps c (repeatWhile e a) y z l) : Steps c (repeatWhile e a) x z (1+k+l) :=
  h.elim fun _ h => g.elim fun _ g => (Run.more hx he h g).steps

end Steps
end NormANN.Asm
