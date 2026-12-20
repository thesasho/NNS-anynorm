import NormANN.Source.Proof.QueryImage

namespace NormANN.Source.Query
open WordRam RamLang Port Arithmetic Distance
open Solver (Problem livePaint)
open scoped Classical

set_option maxHeartbeats 2500000
set_option maxRecDepth 24000

def oneTree (n d k : Nat) := pathWork d k (height n)+70
def forestWork (n d k : Nat) := oneTree n d k*copies n k+40

private def lookupLoop := atStep 4 lookupFn.body
private def more : Condition := ⟨.ne,.local 3,.literal 0⟩

private def regs (n d k p a count : Nat) (r : Option (Word w)) : Locals w :=
  [p,retained n d k,a,count,p+9,treeWords n d k,p+12].map (some ∘ word w) ++ [r]

variable {c : Context d w} {p a free : Nat} {m t : DataMemory w}
    {S : Setup d} {P : Fin n → Tuple d} {N : John d} {q : Tuple d}
    {hw : 10*digits d S.k ≤ w}

theorem lookup_loop (lib : Routines c.p) (h : Input c p S N P q m) (room : 224 ≤ free)
    (trees : Fin j → S.Tree n)
    (placed : ∀ i, Asm.Placed (Codec.raw m) S hw (retained n d S.k) n
      (a+treeWords n d S.k*i.val) (trees i)) (depth : ∀ i, (trees i).depth ≤ height n)
    (hn : n < modulus w) (hj : j < modulus w) (r : Option (Word w)) :
    ∃ t k, Run c free lookupLoop (regs n d S.k p a j r) m
      (.returned (answer w (firstSome (S.search P q) j trees))) t
      (oneTree n d S.k*j+14) 224 k ∧ Keeps m t (livePaint p d) := by
  induction j generalizing m a r with
  | zero =>
    refine ⟨m,0,?_,Keeps.refl _⟩
    apply Run.weaken
    · apply Run.seq
      · exact Run.pure (.whileFalse (by change Except.ok (word w 0 != word w 0) = _; simp))
      exact Run.pure (.ret rfl)
    all_goals simp [Compiler.conditionCost,Compiler.atom,Compiler.epilogue]
  | succ j ih =>
    have guard : more.eval (regs n d S.k p a (j+1) r) = .ok true :=
      congrArg Except.ok (nonzero hj)
    have first := placed 0
    simp only [Fin.val_zero,mul_zero,add_zero] at first
    obtain ⟨s,k,run,keep⟩ := path_run (free := free-20) lib.path h (by omega) first (depth 0)
    rw [firstSome]
    cases eq : S.search P q (trees 0) with
    | some i =>
      rw [eq] at run
      refine ⟨s,k,?_,keep⟩
      apply Run.weaken
      · run_stop
        apply Run.exit guard
        · invoke_fn lib.search from_lib lib with_frame 20 using run
          run_stop
          apply Run.branchTrue
          · exact congrArg Except.ok (nonzero (i := i.val) (by omega))
          exact Run.pure (.ret rfl)
        · trivial
      · rw [Nat.mul_succ]
        unfold oneTree more
        run_cost
      · decide
      · rfl
    | none =>
      rw [eq] at run
      have next (i : Fin j) : Asm.Placed (Codec.raw s) S hw (retained n d S.k) n
          (a+treeWords n d S.k+treeWords n d S.k*i.val) (trees i.succ) := by
        have tail := h.placed keep (placed i.succ)
        rw [Fin.val_succ,Nat.mul_succ,add_comm (treeWords _ _ _ * _),← add_assoc] at tail
        exact tail
      obtain ⟨t,k',tail,frame⟩ := ih (h.after keep) (fun i => trees i.succ) next
        (fun i => depth i.succ) (by omega) (some 0)
      refine ⟨t,k+k',?_,keep.trans frame⟩
      apply Run.weaken
      · apply Run.again guard
        · invoke_fn lib.search from_lib lib with_frame 20 using run
          apply Run.seq
          · apply Run.branchFalse
            · change Except.ok ((0 : Word w) != 0) = _
              simp
            exact Run.pure .skip
          run_math (word_add _ _)
          run_locals
          exact Run.pure (Eval.binary rfl rfl (decrement h.arena.width j) rfl)
        · exact tail
      · rw [Nat.mul_succ]
        unfold oneTree more
        run_cost
      · decide
      · omega

theorem lookup_run (lib : Routines c.p) (h : Input c p S N P q m) (room : 224 ≤ free)
    {idx : S.Index n} (placed : Asm.Indexed (Codec.raw m) S hw P idx)
    (depth : ∀ i, (idx i).depth ≤ height n)
    (hn : n < modulus w) (hj : copies n S.k < modulus w)
    (hc : m (word w (p+9)) = word w (copies n S.k))
    (hs : m (word w (p+12)) = word w (treeWords n d S.k)) :
    ∃ t k, Returns c free lookupFn [word w p,word w (retained n d S.k),word w (4*d*n)] m
      (answer w (S.query P q idx)) t (forestWork n d S.k) 224 k ∧ Keeps m t (livePaint p d) := by
  obtain ⟨t,k,run,frame⟩ := lookup_loop (a := 4*d*n) lib h room idx placed.2 depth hn hj none
  refine ⟨t,k,?_,frame⟩
  apply Run.weaken
  · run_math (word_add _ _)
    run_read (h.arena.read (x := p+9) (by omega)) eqn hc
    run_math (word_add _ _)
    run_read (h.arena.read (x := p+12) (by omega)) eqn hs
    exact run
  · unfold forestWork
    run_cost
  · decide
  · omega

end NormANN.Source.Query
