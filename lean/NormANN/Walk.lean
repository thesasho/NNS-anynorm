import NormANN.Records
namespace NormANN.Setup
open WordRam
noncomputable section
variable (S : Setup d)

open scoped Classical in
def walk (hw : 10*digits d S.k ≤ w) (mem : DataMemory w) (P : Fin n → Tuple d)
    (q : Tuple d) : ℕ → ℕ → Option (Fin n)
  | 0, _ => none
  | t+1, b =>
    let tag := (mem (word w b)).toNat
    if tag = 0 then none else
    let id := (mem (word w (b+1))).toNat
    if hi : id < n then
      let i : Fin n := ⟨id,hi⟩
      if tag = 1 then (if S.answers (P i) q then some i else none)
      else if tag = 2 then
        if S.answers (P i) q then some i else walk hw mem P q t (b+2)
      else
        let ω := (S.sampleCodec hw).get mem (b+3)
        let l := (mem (word w (b+2))).toNat
        let a := b+3+sampleWords d S.k
        if S.paint (P i) ω q then walk hw mem P q t (a+l) else walk hw mem P q t a
    else none

variable {S}
theorem walk_correct {hw : 10*digits d S.k ≤ w} {mem : DataMemory w} (P : Fin n → Tuple d)
    (q : Tuple d) (tree : S.Tree n) (hn : n < 2^w) (hw' : 3 < 2^w)
    {b t : ℕ} (st : Stores mem b (tree.write hw))
    (size : (tree.write hw).length < 2^w) (ht : tree.depth < t) :
    S.walk hw mem P q t b = S.search P q tree := by
  have h0 := word_toNat_of_lt (w := w) (n := 0) (by unfold modulus; omega)
  have h1 := word_toNat_of_lt (w := w) (n := 1) (by unfold modulus; omega)
  have h2 := word_toNat_of_lt (w := w) (n := 2) (by unfold modulus; omega)
  have h3 := word_toNat_of_lt (w := w) hw'
  have hid (i : Fin n) := word_toNat_of_lt (w := w) (i.isLt.trans hn)
  induction tree generalizing t b with
  | fail s =>
    cases t with
    | zero => omega
    | succ t =>
      rw [Tree.write] at st
      simp only [walk,st.head,h0,↓reduceIte,search]
  | leaf i =>
    cases t with
    | zero => omega
    | succ t =>
      rw [Tree.write] at st
      rw [walk]; dsimp only; rw [st.head,h1,if_neg one_ne_zero,st.tail.head,hid,dif_pos i.isLt,if_pos rfl,search]
  | fork s r sub ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [Tree.depth] at ht
      have hl : (sub false).depth < t := by omega
      have hr : (sub true).depth < t := by omega
      cases r with
      | center i =>
        rw [Tree.write] at st size
        simp only [List.length_cons] at size
        have he := ih false st.tail.tail (by omega) hl
        rw [search,route]
        rw [walk]; dsimp only
        rw [st.head,h2,if_neg (by decide),st.tail.head,hid,dif_pos i.isLt,if_neg (by decide),if_pos rfl,he]
        by_cases h : S.answers (P i) q <;> simp [h]
      | cut i ω =>
        rw [Tree.write] at st size
        simp only [List.length_cons,List.length_append] at size
        have hl' : ((sub false).write hw).length < 2^w := by omega
        have coin := (S.sampleCodec hw).replay _ st.tail.tail.tail.left
        have children := st.tail.tail.tail.right
        rw [Codec.encode_length] at children
        have el := ih false children.left hl' hl
        have er := ih true children.right (by omega) hr
        rw [search,route]
        simp only [walk,st.head,st.tail.head,st.tail.tail.head,h3,hid,Fin.isLt,↓reduceDIte,
          show (3:ℕ) ≠ 0 by decide, show (3:ℕ) ≠ 1 by decide,show (3:ℕ) ≠ 2 by decide,
          ↓reduceIte,word_toNat_of_lt hl',coin,el,er]
        cases S.paint (P i) ω q <;> rfl

end
end NormANN.Setup
