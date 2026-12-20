import NormANN.Source.Proof.Draw

namespace NormANN.Source.Build
open WordRam RamLang Port Arithmetic Distance
open Solver (Problem livePaint)
open Asm (Zone Segment ids ids_length span footprint capacity arena)
open scoped Classical

set_option maxHeartbeats 3000000
set_option maxRecDepth 26000

def BlockAt (c : Context d w) (S : Setup d) (j : Nat) (v : Fin l → S.Draw n) :=
  ∀ i, RandomAt c S (j+drawSpan d S.k*i.val) (v i)

def nodeWork (d k size : Nat) := (drawWork d k size+100)*trialCap k+18*size+250

private def loop := atStep 10 sampleFn.body
private def more : Condition := ⟨.ne,.local 11,.literal 0⟩
private def regs (p src len dst a j d k l : Nat) (r : Option (Word w)) : Locals w :=
  [p,src,len,dst,a,j,2^Nat.clog 2 len,w,p+4,Nat.clog 2 len,len-1,l,p+10,
    drawSpan d k,sampleWords d k,p+11].map (some ∘ word w) ++ [r]

variable {c : Context d w} {p a src dst free : Nat} {m t u : DataMemory w}
    {S : Setup d} {P : Fin n → Tuple d} {N : John d} {X : Group n}
    {hw : 10*digits d S.k ≤ w} {z : Fin n} {ω : S.Coins}

theorem tag_ne_zero (h : 5 < modulus w) (r : S.Rule n) :
    (tag w (some r) != 0) = true := by
  cases r
  · exact nonzero (i := 1) (by omega)
  · exact nonzero (i := 2) (by omega)

theorem sample_loop (lib : Sampling c.p) (h : Task c p S N P m X a src dst) (room : 268 ≤ free)
    (hx : X.Nonempty) {v : Fin l → S.Draw n} (block : BlockAt c S j v)
    (hl : l < modulus w) (tmp : Option (Word w)) :
    let res := firstSome (S.draw P X) l v
    ∃ t k, Run c free loop (regs p src X.card dst a j d S.k l tmp) m
      (.returned (tag w res)) t ((drawWork d S.k X.card+100)*l+15) 268 k ∧
      Changes p d m t (patch d S.k a dst X.card) ∧
      ∀ r, res = some r → Selected t S P X a dst r := by
  induction l generalizing m j tmp with
  | zero =>
    refine ⟨m,0,?_,Changes.refl _,by simp [firstSome]⟩
    apply Run.weaken
    · apply Run.seq
      · exact Run.pure (.whileFalse (by change Except.ok (word w 0 != word w 0) = _; simp))
      exact Run.pure (.ret rfl)
    all_goals simp [Compiler.conditionCost,Compiler.atom,Compiler.epilogue]
  | succ l ih =>
    have guard : more.eval (regs p src X.card dst a j d S.k (l+1) tmp) = .ok true :=
      congrArg Except.ok (nonzero hl)
    have first := block 0
    simp only [Fin.val_zero,mul_zero,add_zero] at first
    obtain ⟨s,k,run,f,ok⟩ := draw_run (free := free-20) lib h (by omega) hx first
    dsimp only
    rw [firstSome]
    cases result : S.draw P X (v 0) with
    | some r =>
      rw [result] at run ok
      refine ⟨s,k,?_,f,ok⟩
      apply Run.weaken
      · run_stop
        apply Run.exit guard
        · invoke_fn lib.draw from_lib lib with_frame 20 using run
          run_stop
          apply Run.branchTrue
          · exact congrArg Except.ok (tag_ne_zero h.arena.width r)
          exact Run.pure (.ret rfl)
        · trivial
      · rw [Nat.mul_succ]; unfold more; run_cost
      · decide
      · rfl
    | none =>
      rw [result] at run
      have next : BlockAt c S (j+drawSpan d S.k) (fun i : Fin l => v i.succ) := by
        intro i
        have tail := block i.succ
        rw [Fin.val_succ,Nat.mul_succ,add_comm (drawSpan _ _ * _),←add_assoc] at tail
        exact tail
      obtain ⟨t,k',tail,g,sel⟩ := ih (h.after f) next (by omega) (some 0)
      refine ⟨t,k+k',?_,f.trans g,sel⟩
      apply Run.weaken
      · apply Run.again guard
        · invoke_fn lib.draw from_lib lib with_frame 20 using run
          apply Run.seq
          · apply Run.branchFalse
            · change Except.ok ((0 : Word w) != 0) = _
              simp
            exact Run.pure .skip
          run_math (word_add _ _)
          run_locals
          exact Run.pure (Eval.binary rfl rfl (decrement h.arena.width l) rfl)
        · exact tail
      · rw [Nat.mul_succ]; unfold more; run_cost
      · decide
      · omega

theorem sample_run (lib : Sampling c.p) (h : Task c p S N P m X a src dst) (room : 268 ≤ free)
    (hx : X.Nonempty) {v : S.Block n} (block : BlockAt c S j v) :
    ∃ t k, Returns c free sampleFn
      [word w p,word w src,word w X.card,word w dst,word w a,word w j] m
      (tag w (S.node P X v)) t (nodeWork d S.k X.card) 268 k ∧
      Changes p d m t (patch d S.k a dst X.card) ∧
      ∀ r, S.node P X v = some r → Selected t S P X a dst r := by
  have fit : 4096*X.card < modulus w :=
    (Nat.mul_le_mul_left _ (show X.card ≤ n by simpa using Finset.card_le_univ X)).trans_lt h.fitN
  have bits : Nat.clog 2 X.card ≤ w :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Asm.mask_fit hx.card_pos fit) |>.le
  have size : Nat.clog 2 X.card ≤ X.card :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le
  have := h.arena.width
  have count : Returns c (free-5) Sizing.count [word w (X.card-1),word w 1] m
      (word w (Nat.clog 2 X.card)) m (16+18*Nat.clog 2 X.card) 0 :=
    Run.pure (Sizing.count_pred (by decide : 0 < 1) (by omega) hx.card_pos (by omega))
  have power : Returns c (free-8) Sizing.power [word w w,word w (Nat.clog 2 X.card)] m
      (word w (2^Nat.clog 2 X.card)) m 33 0 := Run.pure (Sizing.power_eval bits)
  obtain ⟨t,k,run,f,ok⟩ := sample_loop lib h room hx block h.trialsFit none
  refine ⟨t,k,?_,f,ok⟩
  apply Run.weaken
  · run_math (word_add _ _)
    run_read (h.arena.read (x := p+4) (by omega)) eqn h.params.width
    run_math (word_sub _ _ (by omega) hx.card_pos)
    invoke_fn lib.count from_lib lib with_frame 5 using count
    invoke_fn lib.power from_lib lib with_frame 8 using power
    run_math (word_add _ _)
    run_read (h.arena.read (x := p+10) (by omega)) eqn h.trials
    run_math (word_add _ _)
    run_read (h.arena.read (x := p+11) (by omega)) eqn h.sample
    run_math (word_add _ _)
    exact run
  · unfold nodeWork; run_cost
  · decide
  · omega

end NormANN.Source.Build
