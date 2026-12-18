import NormANN.Walk
namespace NormANN
open WordRam
noncomputable section

theorem first_congr {Ω W : Type*} (f : Ω → Option α) (g : W → Option α)
    (n : ℕ) (x : Fin n → Ω) (y : Fin n → W) (h : ∀ i, f (x i) = g (y i)) :
    firstSome f n x = firstSome g n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [firstSome,firstSome,h 0,ih _ (fun i => y i.succ) (fun i => h i.succ)]

theorem id_location (i : Fin n) (j : Fin d) (l : Fin 4) :
    4*d*i.val+4*j.val+l.val < 4*d*n := by
  have h := Nat.mul_le_mul_left (4*d) i.isLt
  have h' := Nat.mul_le_mul_left 4 j.isLt
  rw [Nat.mul_succ] at h h'
  omega

theorem tree_location (i : Fin (copies n k)) (j : ℕ) (hj : j < treeWords n d k) :
    root n d k i.val + j < retained n d k := by
  have h := Nat.mul_le_mul_left (treeWords n d k) i.isLt
  rw [Nat.mul_succ] at h
  unfold retained root; omega

namespace Setup
variable {S : Setup d}

def packIndex (hw : 10*digits d S.k ≤ w) (idx : S.Index n) (mem : DataMemory w) : DataMemory w :=
  fun a =>
    if a.toNat < 4*d*n then mem a else
    let off := a.toNat - 4*d*n
    let len := treeWords n d S.k
    if hi : off/len < copies n S.k then
      ((idx ⟨off/len,hi⟩).write hw).getD (off%len) 0
    else 0

theorem stored_build (hw : 10*digits d S.k ≤ w) (P : Fin n → Tuple d)
    {mem : DataMemory w} (data : ∀ i, containsPoint mem (4*d*i.val) (P i))
    (hn : 1 ≤ n) (fit : retained n d S.k < 2^w) (u : S.Randomness n) :
    S.Stored hw (packIndex hw (S.build P u) mem) P (S.build P u) := by
  constructor
  · intro i j l
    have ha := id_location i j l
    rw [packIndex,word_toNat,if_pos ((Nat.mod_le _ _).trans_lt ha)]
    exact data i j l
  · intro i j
    have hj := j.isLt.trans_le (S.build_fits hw P hn u i)
    have ha := tree_location i j.val hj
    have hp : 0 < treeWords n d S.k := by omega
    have he : root n d S.k i.val + j.val - 4*d*n = treeWords n d S.k*i.val + j.val := by
      unfold root; omega
    unfold packIndex
    rw [word_toNat_of_lt (ha.trans fit),if_neg (by unfold root; omega)]
    dsimp only
    rw [he,Nat.mul_add_div hp,Nat.div_eq_of_lt hj,Nat.add_zero,dif_pos i.isLt,
      Nat.mul_add_mod,Nat.mod_eq_of_lt hj,List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem j.isLt]
    rfl

def lookup (S : Setup d) (n : ℕ) (hw : 10*digits d S.k ≤ w) (mem : DataMemory w) :=
  let P : Fin n → Tuple d := fun i => readPoint mem (4*d*i.val)
  let q : Tuple d := readPoint mem (retained n d S.k)
  firstSome (fun i : Fin (copies n S.k) =>
    S.walk hw mem P q (height n+1) (root n d S.k i.val)) _ id

theorem lookup_correct {hw : 10*digits d S.k ≤ w} {P : Fin n → Tuple d}
    (u : S.Randomness n) {mem out : DataMemory w} (st : S.Stored hw mem P (S.build P u))
    (eq : ∀ a : Addr w, a.toNat < retained n d S.k → out a = mem a)
    (hn : 1 ≤ n) (hn' : n < 2^w) (hw' : 3 < 2^w) (fit : treeWords n d S.k < 2^w)
    (bw : S.B ≤ w) (box : ∀ i, InBox (2*S.B) (P i))
    {q : Tuple d} (hq : InBox (2*S.B) q) (data : containsPoint out (retained n d S.k) q) :
    S.lookup n hw out = S.query P q (S.build P u) := by
  have size := S.build_fits hw P hn u
  have moved := st.frame eq size
  have wp : 0 < w := Nat.pos_of_ne_zero (by intro he; simp [he] at hw')
  have hp : (fun i : Fin n => readPoint out (4*d*i.val)) = P :=
    funext fun i => point_eq (moved.1 i) wp (box i) bw
  unfold lookup query
  rw [hp,point_eq data wp hq bw]
  apply first_congr
  intro i
  exact walk_correct P q (S.build P u i) hn' hw' (moved.2 i)
    ((size i).trans_lt fit) (Nat.lt_succ_of_le ((S.build_size P u).2.1 i))

end Setup
end
end NormANN
