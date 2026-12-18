import NormANN.Storage
namespace NormANN
open WordRam

def stride (d k : ℕ) := 3+sampleWords d k
def treeWords (n d k : ℕ) := stride d k*(4*n)
def root (n d k i : ℕ) := 4*d*n + treeWords n d k*i
def retained (n d k : ℕ) := root n d k (copies n k)

noncomputable section
namespace Setup
variable {S : Setup d}

def Tree.write (hw : 10*digits d S.k ≤ w) : S.Tree n → List (Word w)
  | .fail _ => [word w 0]
  | .leaf i => [word w 1,word w i.val]
  | .fork _ r sub =>
    let l := (sub false).write hw
    match r with
    | .center i => word w 2 :: word w i.val :: l
    | .cut i ω =>
      word w 3 :: word w i.val :: word w l.length ::
        ((S.sampleCodec hw).encode ω ++ (l ++ (sub true).write hw))

theorem Tree.size (hw : 10*digits d S.k ≤ w) (tree : S.Tree n) :
    (tree.write hw).length ≤ stride d S.k*(2*tree.count+1) := by
  have hs : 3 ≤ stride d S.k := Nat.le_add_right _ _
  induction tree with
  | fail s =>
    simp only [write,List.length_singleton,count]
    split <;> simp only [Nat.mul_zero,Nat.mul_one,Nat.zero_add] <;> omega
  | leaf i =>
    simp only [write,List.length_cons,List.length_nil,count]
    omega
  | fork s r sub ih =>
    have hl := ih false
    have hr := ih true
    have he : stride d S.k*(2*(1+(sub false).count+(sub true).count)+1) =
        stride d S.k*(2*(sub false).count+1) + stride d S.k*(2*(sub true).count+1) +
        stride d S.k := by ring
    cases r <;> simp only [count,write,List.length_cons,List.length_append,Codec.encode_length,he]
    · omega
    · unfold stride at *; omega

theorem build_fits (S : Setup d) (hw : 10*digits d S.k ≤ w) (P : Fin n → Tuple d)
    (hn : 1 ≤ n) (u : S.Randomness n) (i : Fin (copies n S.k)) :
    ((S.build P u i).write hw).length ≤ treeWords n d S.k := by
  have ht := (S.tree_size P (height n) Finset.univ (u i) (by simpa using enough n)).1
  rw [Finset.card_univ,Fintype.card_fin] at ht
  refine ((S.build P u i).size hw).trans (Nat.mul_le_mul_left _ ?_)
  unfold build; omega

def Stored (S : Setup d) (hw : 10*digits d S.k ≤ w) (mem : DataMemory w)
    (P : Fin n → Tuple d) (idx : S.Index n) :=
  (∀ i, containsPoint mem (4*d*i.val) (P i)) ∧
  ∀ i, Stores mem (root n d S.k i.val) ((idx i).write hw)

theorem Stored.frame {hw : 10*digits d S.k ≤ w} {mem out : DataMemory w}
    {P : Fin n → Tuple d} {idx : S.Index n} (st : S.Stored hw mem P idx)
    (eq : ∀ a : Addr w, a.toNat < retained n d S.k → out a = mem a)
    (size : ∀ i, ((idx i).write hw).length ≤ treeWords n d S.k) :
    S.Stored hw out P idx := by
  constructor
  · intro i j l
    have h1 := Nat.mul_le_mul_left (4*d) i.isLt
    rw [Nat.mul_succ] at h1
    have h2 := Nat.mul_le_mul_left 4 j.isLt
    rw [Nat.mul_succ] at h2
    have ha : (word w (4*d*i.val + 4*j.val+l.val)).toNat < retained n d S.k := by
      rw [word_toNat]; apply (Nat.mod_le _ _).trans_lt
      unfold retained root; omega
    exact (eq _ ha).trans (st.1 i j l)
  · intro i
    refine (st.2 i).frame ?_ eq
    have hi := Nat.mul_le_mul_left (treeWords n d S.k) i.isLt
    rw [Nat.mul_succ] at hi
    unfold retained root
    have := size i
    omega

end Setup
end
end NormANN
