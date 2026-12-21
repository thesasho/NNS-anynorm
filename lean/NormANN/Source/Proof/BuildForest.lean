import NormANN.Source.Proof.BuildTree


namespace NormANN.Source.Build
open WordRam RamLang Port Arithmetic Distance
open Solver (Problem livePaint)
open Asm (Zone Segment ids ids_length span footprint capacity arena)
open scoped Classical

set_option maxHeartbeats 3000000
set_option maxRecDepth 26000

private def state (p n d k i : Nat) (tmp : Option (Word w)) : Locals w :=
  [p,retained n d k,p+5,copies n k,p+9,i].map (some ∘ word w) ++ [tmp]

private def loop := firstLoop (atStep 5 entryFn.body)
def work (n d k : Nat) := (treeWork n d k+46)*copies n k+60

variable {c : Context d w} {p a src dst free : Nat} {m t u : DataMemory w}
    {S : Setup d} {P : Fin n → Tuple d} {N : John d} {X : Group n}
    {hw : 10*digits d S.k ≤ w} {z : Fin n} {ω : S.Coins}

theorem entry_run (lib : Routines c.p) (h : Builder c p S N P m) (room : 336 ≤ free)
    (hn : 0 < n) (hw : 10*digits d S.k ≤ w) (hl : Nat.clog 2 n ≤ w)
    (hf : copies n S.k < modulus w) (kept : m (word w (p+5)) = word w (retained n d S.k)) :
    ∃ t k, Returns c free entryFn [word w p] m (word w (retained n d S.k)) t
      (work n d S.k) 336 k ∧
      Asm.Indexed (Codec.raw t) S hw P (S.build P ((S.forestCodec hw hl).get c.e.ρ 0)) := by
  let idx := S.build P ((S.forestCodec hw hl).get c.e.ρ 0)
  let inv := fun j (_ : Option (Word w)) t =>
    Builder c p S N P t ∧ ∀ i : Fin (copies n S.k), i.val < j →
      Asm.Placed (Codec.raw t) S hw (root n d S.k i.val+treeWords n d S.k) n
        (root n d S.k i.val) (idx i)
  let cost := treeWork n d S.k+40
  have guard : ∀ i, i ≤ copies n S.k → ∀ a s, inv i a s →
      (loopTest loop).eval (state p n d S.k i a) = .ok (decide (i < copies n S.k)) :=
    fun _ hi _ _ _ => congrArg Except.ok (lt_guard hf hi)
  have steps := Run.bounded (c := c) (free := free) (body := loopBody loop)
    (copies n S.k) cost 336 cost (state p n d S.k) inv none ⟨h,fun _ hi => by omega⟩ guard
  have step (i : Fin (copies n S.k)) (s : DataMemory w) tmp (hs : inv i.val tmp s) :
      ∃ t r k, Run c free (loopBody loop) (state p n d S.k i.val tmp) s
        (.next (state p n d S.k (i.val+1) r)) t cost 336 k ∧ k ≤ cost ∧ inv (i.val+1) r t := by
    obtain ⟨t,k,tree,ht,keep,placed⟩ := tree_run (free := free-28) lib hs.1 (by omega) hn hw hl i
    refine ⟨t,some 0,k,?_,tree.charges.trans (Nat.le_add_right ..),ht,?_⟩
    · apply Run.weaken
      · invoke_fn lib.treeFn from_lib lib with_frame 28 using tree
        run_locals
        exact Run.pure (Eval.binary rfl rfl (word_add _ _) rfl)
      · unfold cost; run_cost
      · decide
      · simp
    · intro j hj
      by_cases eq : j = i
      · subst j; exact placed
      have hji : j.val < i.val := by omega
      have bound : root n d S.k j.val + treeWords n d S.k ≤ root n d S.k i.val := by
        have hx := Nat.mul_le_mul_left (treeWords n d S.k) hji
        rw [Nat.mul_succ] at hx; unfold root; omega
      exact (hs.2 j hji).frame le_rfl (fun x _ hx => keep x (hx.trans_le bound))
  obtain ⟨t,tmp,k,run,_,ht,placed⟩ := steps step
  refine ⟨t,k,?_,fun i j l => (ht.row i).get j l,fun i =>
    (placed i i.isLt).frame (Asm.end_of_tree i d) (fun _ _ _ => rfl)⟩
  apply Run.weaken
  · run_math (word_add _ _)
    run_read (h.arena.read (x := p+5) (by omega)) eqn kept
    run_math (word_add _ _)
    run_read (h.arena.read (x := p+9) (by omega)) eqn h.copiesAt
    run_pure
    apply Run.seq
    · exact run
    exact Run.pure (.ret rfl)
  · unfold cost work
    -- Check the loop arithmetic independently of the large formulas for
    -- the cost of one tree and the number of trees.
    generalize treeWork n d S.k = ticks, copies n S.k = trees
    as_aux_lemma =>
      rw [show ticks+40+6 = ticks+46 by rfl]
      run_cost
  · decide
  · simp

end NormANN.Source.Build
