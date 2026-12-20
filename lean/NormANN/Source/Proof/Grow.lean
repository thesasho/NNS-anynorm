import NormANN.Source.Proof.Terminals

namespace NormANN.Source.Build
open WordRam RamLang Port Arithmetic Distance
open Solver (Problem livePaint)
open Asm (Zone Segment ids ids_length span footprint capacity arena)
open scoped Classical

set_option maxHeartbeats 3000000
set_option maxRecDepth 26000

open Asm (blockSpan cap_ge stride_min)

def Layered (c : Context d w) (S : Setup d) (j : Nat) (u : S.Tape n t) :=
  ∀ i, BlockAt c S (j+blockSpan d S.k*i.val) (u i)

variable {c : Context d w} {p a src dst free : Nat} {m t u : DataMemory w}
    {S : Setup d} {P : Fin n → Tuple d} {N : John d} {X : Group n}
    {hw : 10*digits d S.k ≤ w} {z : Fin n} {ω : S.Coins}

theorem Layered.tail {t : Nat} {u : S.Tape n (t+1)} (h : Layered c S j u) :
    Layered c S (j+blockSpan d S.k) (fun i : Fin t => u i.succ) := by
  intro i
  have he := h i.succ
  rw [Fin.val_succ,Nat.mul_succ,add_comm (blockSpan _ _ * _),←add_assoc] at he
  exact he

theorem grow_run (lib : Trees c.p) (h : Queued c p S N P m X a src dst j next) (room : 304 ≤ free)
    (hw : 10*digits d S.k ≤ w) (tape : S.Tape n depth) (hd : Layered c S j tape)
    (ht : Enough X.card depth) :
    Built c p free m S hw (S.grow P depth X tape) a src dst X.card next
      (growWork d S.k X.card depth) := by
  induction depth generalizing m X a src dst j next with
  | zero =>
    simp [Enough] at ht
    have hx : X.card = 0 := by simp [ht]
    rw [Setup.grow,show Setup.Tree.fail X.card = Setup.Tree.fail (S := S) (n := n) 0 by rw [hx]]
    exact empty_run lib h room hw hx _
  | succ depth ih =>
    rw [Setup.grow]
    split
    · rename_i hx
      split
      · exact leaf_run lib h room hw hx (by assumption) _
      rename_i hl
      have size : 2 ≤ X.card := by omega
      have first : BlockAt c S j (tape 0) := by simpa only [Fin.val_zero,mul_zero,add_zero] using hd 0
      obtain ⟨s,k,sample,f,ok⟩ := sample_run (free := free-17-19) lib.sampling h.toTask
        (by omega) hx first
      have task := h.toTask.after f
      have frame := f.mono (patch_sub (src := src))
      have := h.zone.upper
      have := h.keep
      have := h.arena.fit
      have := h.zone.seg.end2
      have := h.top
      have := stride_min d S.k h.valid.hd
      have := cap_ge d S.k X.card
      have large := lt_word (w := w) (i := 1) (n := X.card) (by omega) size
      have ne : (word w X.card == word w 1) = false :=
        Bool.eq_false_iff.mpr (mt (beq_iff_eq.trans (word_eq_iff_of_lt (by omega) (by omega))).mp
          (by omega))
      cases eq : S.node P X (tape 0) with
      | none =>
        rw [eq] at sample
        let v := update s (word w a) 0
        have step : Returns c (free-17) processFn [word w p,word w a] m (word w next) v
            (nodeWork d S.k X.card+1000) 287 k := by
          apply Run.weaken
          · open_job h at_node a
            apply Run.seq
            · apply Run.branchFalse
              · exact congrArg Except.ok ne
              exact Run.pure .skip
            apply Run.seq
            · apply Run.branchTrue
              · exact congrArg Except.ok large
              invoke_fn lib.sampleFn from_lib lib with_frame 19 using sample
              apply Run.branchFalse
              · change Except.ok ((0 : Word w) != 0) = _; simp
              exact Run.pure .skip
            run_write (h.write (a := a) (by omega)) eqn rfl
            exact Run.pure (.ret rfl)
          · run_cost
          · decide
          · omega
        have cost : nodeWork d S.k X.card+1000+40 ≤ growWork d S.k X.card (depth+1) :=
          (node_price ..).trans (Nat.mul_le_mul_right _ (by nlinarith))
        exact ⟨v,(Progress.one lib h.toTask room step).weaken cost,
          frame.store (by omega) (.inl (by unfold span; omega)),
          .fail h.zone.pos (by omega) (update_same ..)⟩
      | some r =>
        rw [eq] at sample
        have sh := Setup.node_shrinks hx eq
        have hc := Setup.children P X r
        have fits := Asm.cap_children d S.k hc (sh.strict P hx false) (sh.strict P hx true) size
        obtain ⟨v,fork,g,pushed⟩ := fork_run (j := j) (next := next) (free := free-17-32)
          lib task (by omega) (ok _ eq) fits
        have step : Returns c (free-17) processFn [word w p,word w a] m (word w (a+stride d S.k)) v
            (nodeWork d S.k X.card+1000) 287 k := by
          apply Run.weaken
          · open_job h at_node a
            apply Run.seq
            · apply Run.branchFalse
              · exact congrArg Except.ok ne
              exact Run.pure .skip
            run_stop
            apply Run.branchTrue
            · exact congrArg Except.ok large
            invoke_fn lib.sampleFn from_lib lib with_frame 19 using sample
            apply Run.branchTrue
            · exact congrArg Except.ok (tag_ne_zero h.arena.width r)
            invoke_fn lib.fork from_lib lib with_frame 32 using fork
            exact Run.pure (.ret rfl)
          · run_cost
          · decide
          · omega
        have writes := frame.trans g
        have children := combine (sub := fun b => S.grow P depth (S.child P X r b)
            (fun i => tape i.succ))
          (h.toBuilder.subtree h.zone writes) h.zone pushed fits
          (fun q => ih q _ hd.tail (sh.enough P false ht))
          (fun _ q => ih q _ hd.tail (sh.enough P true ht))
        exact (Built.prepend children (Progress.one lib h.toTask room step) writes).weaken
          (grow_price d S.k depth size hc)
    · rename_i hx
      exact empty_run lib h room hw (by simpa using hx) _

end NormANN.Source.Build
