import NormANN.Source.Proof.Descend

namespace NormANN.Source.Query
open WordRam RamLang Port Arithmetic Distance
open Solver (Problem livePaint)
open scoped Classical

set_option maxHeartbeats 2500000
set_option maxRecDepth 24000

def pathWork (d k depth : Nat) := (hopWork d k+4)*(depth+1)+40

variable {c : Context d w} {p a free : Nat} {m t : DataMemory w}
    {S : Setup d} {P : Fin n → Tuple d} {N : John d} {q : Tuple d}
    {hw : 10*digits d S.k ≤ w}

private def always : Condition := ⟨.eq,.literal 1,.literal 1⟩
private theorem test (l : Locals w) : always.eval l = .ok true := by
  change Except.ok (word w 1 == word w 1) = _
  simp

private theorem finish {count depth d k : Nat} {l : Locals w} {value : Word w}
    {c : Context d w}
    (run : Run c free hop l m (.returned value) t (hopWork d k) 204 count) :
    Run c free loop l m (.returned value) t ((hopWork d k+4)*(depth+1)) 204 count :=
  (Run.exit (test l) run trivial).weaken
    (by change 2+1+hopWork d k ≤ _; rw [Nat.mul_succ]; omega) le_rfl rfl

theorem loop_run (lib : Library c.p) (h : Input c p S N P q m) (room : 204 ≤ free)
    (tree : S.Tree n) (placed : Asm.Placed (Codec.raw m) S hw (retained n d S.k) n a tree)
    (r : Temp w) :
    ∃ t k, Run c free loop (state n d S.k p a r) m (.returned (answer w (S.search P q tree)))
      t ((hopWork d S.k+4)*(tree.depth+1)) 204 k ∧ Keeps m t (livePaint p d) := by
  induction tree generalizing a m r with
  | fail k =>
    cases placed with
    | fail _ hi tag => exact ⟨m,0,finish (fail_run h hi tag r),Keeps.refl m⟩
  | leaf i =>
    cases placed with
    | leaf _ hi tag id =>
      obtain ⟨t,_,run,frame⟩ := near_run lib h room hi i id (.inl rfl) tag r
      refine ⟨t,1,finish ?_,frame⟩
      rw [Setup.search]
      split <;> rename_i hit
      · rw [ite_eq_left hit] at run
        exact run
      · rw [ite_eq_right hit,ite_eq_left rfl] at run
        exact run
  | fork size rule sub ih =>
    have follow (b : Bool) {j k : Nat} {s : DataMemory w} {tmp : Temp w}
        (child : Asm.Placed (Codec.raw m) S hw (retained n d S.k) n j (sub b))
        (step : Run c free hop (state n d S.k p a r) m (.next (state n d S.k p j tmp)) s
          (hopWork d S.k) 204 k) (frame : Keeps m s (livePaint p d)) :
        ∃ t count, Run c free loop (state n d S.k p a r) m
          (.returned (answer w (S.search P q (sub b)))) t
          ((hopWork d S.k+4)*((Setup.Tree.fork size rule sub).depth+1)) 204 count ∧
          Keeps m t (livePaint p d) := by
      obtain ⟨t,count,tail,keep⟩ := ih b (h.after frame) (h.placed frame child) tmp
      refine ⟨t,k+count,?_,frame.trans keep⟩
      have bound : (sub b).depth+1+1 ≤ (Setup.Tree.fork size rule sub).depth+1 := by
        rw [Setup.Tree.depth]
        cases b <;> omega
      apply (Run.more (test _) step tail).weaken _ le_rfl rfl
      apply le_trans _ (Nat.mul_le_mul_left _ bound)
      rw [Nat.mul_succ _ ((sub b).depth+1)]
      change 2+2+hopWork d S.k+_ ≤ _
      omega
    cases rule with
    | center i =>
      cases placed with
      | center _ hi tag id child =>
        obtain ⟨t,_,run,frame⟩ := near_run lib h room hi i id (.inr rfl) tag r
        rw [Setup.search,Setup.route]
        by_cases hit : S.answers (P i) q
        · rw [ite_eq_left hit] at run ⊢
          exact ⟨t,1,finish run,frame⟩
        · rw [ite_eq_right hit] at run ⊢
          rw [ite_eq_right (by decide : ¬(2:Nat) = 1)] at run
          exact follow false child run frame
    | cut i coins =>
      cases placed with
      | cut _ hi tag id ptr seed _ lc rc =>
        obtain ⟨t,tmp,k,run,frame⟩ := cut_run lib h room hi i id tag ptr seed r
        rw [Setup.search,Setup.route]
        cases dir : S.paint (P i) coins q
        · rw [dir,ite_eq_right (by decide : ¬false = true)] at run
          exact follow false lc run frame
        · rw [dir,ite_eq_left rfl] at run
          exact follow true rc run frame

theorem path_run (lib : Library c.p) (h : Input c p S N P q m) (room : 204 ≤ free)
    {tree : S.Tree n} (placed : Asm.Placed (Codec.raw m) S hw (retained n d S.k) n a tree)
    (depth : tree.depth ≤ height n) :
    ∃ t k, Returns c free pathFn [word w p,word w (retained n d S.k),word w a] m
      (answer w (S.search P q tree)) t (pathWork d S.k (height n)) 204 k ∧
      Keeps m t (livePaint p d) := by
  obtain ⟨t,k,run,frame⟩ := loop_run lib h room tree placed (fun _ => none)
  refine ⟨t,k,?_,frame⟩
  apply Run.weaken
  · run_math (word_add _ _)
    run_read (h.arena.read (x := p+1) (by omega)) eqn h.params.dim
    run_math (word_mul _ _)
    run_math (word_add _ _)
    run_read (h.arena.read (x := p+11) (by omega)) eqn h.sample
    run_math (word_add _ _)
    exact Run.stop run trivial
  · have := Nat.mul_le_mul_left (hopWork d S.k+4) (Nat.add_le_add_right depth 1)
    unfold pathWork
    run_cost
  · decide
  · simp

end NormANN.Source.Query
