import NormANN.NodeCode
namespace NormANN.Asm
open WordRam Exp
set_option maxRecDepth 4096

def deposit (base : Exp) (offset : ℕ) : List Exp → Block
  | [] => .empty
  | x::xs => (write (base+lit offset) x).seq (deposit base (offset+1) xs)

structure Deposited (m t : Store w) (a : ℕ) (xs : List (Word w)) : Prop where
  loc : t.loc = m.loc
  keep : ∀ i, i < a ∨ a+xs.length ≤ i → t.data i = m.data i
  contents : ∀ i, (hi : i < xs.length) → t.data (a+i) = xs[i]

def Pure (e : Exp) :=
  ∀ {w : ℕ} (m t : Store w), t.loc = m.loc → e.eval t = e.eval m

def Storable (e : Exp) := e.Small ∧ Pure e

variable {m t : Store w} {c : Context d w}

theorem deposit_run (c : Context d w) (m : Store w) (base : Exp) (xs : List Exp)
    (hbase : base.depth ≤ 14 ∧ base.cost+2 ≤ 2^30 ∧ Pure base) (hxs : ∀ x ∈ xs, Storable x)
    (he : base.eval m = word w a) (lo : c.protectedWords ≤ a+off)
    (hi : a+off+xs.length ≤ c.top) :
    ∃ t, Steps c (deposit base off xs) m t xs.length ∧
      Deposited m t (a+off) (xs.map (Exp.eval m)) := by
  induction xs generalizing off m with
  | nil => exact ⟨_,(Run.empty c m).steps,rfl,fun _ _ => rfl,fun i h => by simp at h⟩
  | cons x xs ih =>
    have hb : (base+lit off).Small := by
      change max base.depth (1+1) ≤ 14 ∧ base.cost+1+1 ≤ 2^30
      obtain ⟨hd,hc,_⟩ := hbase
      constructor
      · omega
      · omega
    have ha := hxs x (by simp)
    rw [List.length_cons] at hi
    have h1 := Run.write c m (base+lit off) x hb ha.1 (i := a+off) (by
      rw [add_eval,he,lit_eval,word_add]) lo (by omega)
    let s := m.put (a+off) (x.eval m)
    obtain ⟨t,ht,hg⟩ := ih s (fun y hy => hxs y (by simp [hy])) ((hbase.2.2 m s rfl).trans he)
      (off := off+1) (by omega) (by omega)
    have eq : xs.map (Exp.eval s) = xs.map (Exp.eval m) :=
      List.map_congr_left (fun y hy => (hxs y (by simp [hy])).2 m s rfl)
    rw [eq,← add_assoc] at hg
    have run := h1.steps.seq ht
    refine ⟨_,run.weaken (by rw [List.length_cons]; omega),hg.loc,?_,?_⟩
    · intro i h
      simp only [List.map_cons,List.length_cons,List.length_map] at h
      rw [hg.keep _ (by rw [List.length_map]; omega)]
      exact update_other _ _ _ _ (show i ≠ a+off by omega)
    · rintro (_|i) h
      · rw [hg.keep _ (.inl (by omega))]; exact update_same ..
      · simp only [List.map_cons,List.length_cons,Nat.succ_lt_succ_iff] at h
        rw [show a+off+i.succ=a+off+1+i by omega]
        exact hg.contents i h

end NormANN.Asm
