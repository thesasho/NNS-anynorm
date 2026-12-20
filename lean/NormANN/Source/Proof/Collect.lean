import NormANN.Source.Proof.Classify

namespace NormANN.Source.Build
open WordRam RamLang Port Arithmetic Distance
open Solver (Problem livePaint)
open Asm (Zone Segment ids ids_length span footprint capacity arena)
open scoped Classical

set_option maxHeartbeats 3000000
set_option maxRecDepth 26000

def passWork (d k len : Nat) := (classifyWork d k+100)*len+30

private def loop := atStep 1 collectFn.body
private def more : Condition := ⟨.ne,.local 2,.literal 0⟩
private def regs (p src len dst z a : Nat) (cut side : Bool) (count : Nat)
    (r s t : Option (Word w)) : Locals w :=
  [p,src,len,dst,z,a].map (some ∘ word w) ++
    [some (flag w cut),some (flag w side),some (word w count),r,s,t]

variable {c : Context d w} {p a src dst free : Nat} {m t u : DataMemory w}
    {S : Setup d} {P : Fin n → Tuple d} {N : John d} {X : Group n}
    {hw : 10*digits d S.k ≤ w} {z : Fin n} {ω : S.Coins}

theorem collect_loop (lib : Filters c.p) (h : Builder c p S N P m) (room : 219 ≤ free)
    (bound : a+stride d S.k ≤ retained n d S.k) (he : (S.sampleCodec hw).get m (a+3) = ω)
    (z : Fin n) (cut side : Bool)
    (xs : List (Fin n)) (input : Packed m src xs) (count : Nat) (r s v : Option (Word w))
    (low : retained n d S.k ≤ dst) (hi : src+xs.length ≤ arena n d S.k)
    (cap : dst+count+(xs.filter (Asm.judgePred S P z ω cut side)).length ≤ arena n d S.k)
    (sep : src+xs.length ≤ dst+count ∨
      dst+count+(xs.filter (Asm.judgePred S P z ω cut side)).length ≤ src) :
    let ys := xs.filter (Asm.judgePred S P z ω cut side)
    ∃ t k, Run c free loop (regs p src xs.length dst z.val a cut side count r s v) m
      (.returned (word w (count+ys.length))) t ((classifyWork d S.k+100)*xs.length+16) 219 k ∧
      Changes p d m t (span (dst+count) ys.length) ∧ Packed t (dst+count) ys := by
  induction xs generalizing m src count r s v with
  | nil =>
    refine ⟨m,0,?_,Changes.refl _,by simp [Packed,Asm.Packed]⟩
    apply Run.weaken
    · apply Run.seq
      · exact Run.pure (.whileFalse (by change Except.ok (word w 0 != word w 0) = _; simp))
      exact Run.pure (.ret rfl)
    all_goals simp [Compiler.conditionCost,Compiler.atom,Compiler.epilogue]
  | cons i xs ih =>
    let b := color S P z ω cut i
    have test : (flag w b == flag w side) = (Asm.judgePred S P z ω cut side) i := by
      change _ = decide (b = side)
      cases b <;> cases side <;> simp [flag,width_ne_zero h.arena.width]
    have top := h.top
    have fit := h.arena.fit
    rw [List.length_cons] at hi sep
    have guard : more.eval (regs p src (xs.length+1) dst z.val a cut side count r s v) = .ok true :=
      congrArg Except.ok (nonzero (by omega))
    obtain ⟨s',k,run,frame⟩ := classify_run (free := free-15) lib h (by omega) bound he i z cut
    have prep (space : dst+count < arena n d S.k) (dis : src+(xs.length+1) ≤ dst+count ∨ dst+count < src) {mem : DataMemory w} (f : Changes p d m mem (span (dst+count) 1)) :
        Builder c p S N P mem ∧ (S.sampleCodec hw).get mem (a+3) = ω ∧
        Packed mem (src+1) xs := by
      have : 4*d*n ≤ retained n d S.k := Nat.le_add_right ..
      refine ⟨h.after f ?_,(Codec.agrees _ ?_).trans he,input.tail.frame ?_⟩
      · unfold span Asm.arena at *
        omega
      · intro j l u
        unfold stride at bound
        exact f.atLow h.fit (by omega) (by unfold span; omega)
      · intro j l u
        exact f.atLow h.fit (i := j) (by omega) (by unfold span; omega)

    dsimp only
    rw [List.filter_cons] at cap sep ⊢
    cases keep : (Asm.judgePred S P z ω cut side) i
    · simp only [keep,Bool.false_eq_true,if_false] at cap sep ⊢
      have f : Changes p d m s' (fun _ => False) := frame.mono (fun _ e => e.1)
      have h' := h.after f (by simp)
      have he' := (Codec.agrees (S.sampleCodec hw) (x := s') (y := m) (off := a+3)
        (fun _ _ _ => f.atLow h.fit (by unfold stride at bound; omega) id)).trans he
      have tail : Packed s' (src+1) xs :=
        input.tail.frame (fun j _ _ => f.atLow h.fit (i := j) (by omega) id)
      obtain ⟨t,k',rest,change',out⟩ := ih h' he' tail count (some (word w i.val))
        (some (flag w b)) v (by omega) cap (by omega)
      refine ⟨t,k+k',?_,(f.mono (by simp)).trans change',out⟩
      apply Run.weaken
      · apply Run.again guard
        · run_read (h.arena.read (x := src) (by omega)) eqn input.head
          invoke_fn lib.classify from_lib lib with_frame 15 using run
          apply Run.seq
          · apply Run.branchFalse
            · exact congrArg Except.ok (test.trans keep)
            exact Run.pure .skip
          run_math (word_add _ _)
          run_locals
          exact Run.pure (Eval.binary rfl rfl (decrement h.arena.width xs.length) rfl)
        · exact rest
      · rw [List.length_cons,Nat.mul_succ]; unfold more; run_cost
      · decide
      · omega
    · simp only [keep,if_true,List.length_cons] at cap sep ⊢
      let mem := update s' (word w (dst+count)) (word w i.val)
      have f : Changes p d m mem (span (dst+count) 1) :=
        (show Changes p d m s' _ from frame.mono (fun _ e => e.1)).store (by omega)
          (by unfold span; omega)
      obtain ⟨h',he',tail⟩ := prep (by omega) (by omega) f
      obtain ⟨t,k',rest,change',out⟩ := ih h' he' tail (count+1) (some (word w i.val))
        (some (flag w b)) (some (word w (dst+count))) (by omega) (by omega) (by omega)
      rw [show count+((xs.filter (Asm.judgePred S P z ω cut side)).length+1) = count+1+(xs.filter (Asm.judgePred S P z ω cut side)).length by omega]
      refine ⟨t,k+k',?_,(f.mono (by unfold span; omega)).trans
        (change'.mono (by unfold span; omega)),Asm.Packed.cons ?_ ?_⟩
      · apply Run.weaken
        · apply Run.again guard
          · run_read (h.arena.read (x := src) (by omega)) eqn input.head
            invoke_fn lib.classify from_lib lib with_frame 15 using run
            apply Run.seq
            · apply Run.branchTrue
              · exact congrArg Except.ok (test.trans keep)
              run_math (word_add _ _)
              run_write (h.write (a := dst+count) (by omega)) eqn rfl
              run_locals
              exact Run.pure (Eval.binary rfl rfl (word_add _ _) rfl)
            run_math (word_add _ _)
            run_locals
            exact Run.pure (Eval.binary rfl rfl (decrement h.arena.width xs.length) rfl)
          · exact rest
        · rw [Nat.mul_succ]; unfold more; run_cost
        · decide
        · omega
      · rw [←Nat.add_assoc] at out
        exact out
      · exact (change'.atLow h.fit (i := dst+count) (by omega)
          (by unfold span; omega)).trans (update_same ..)

theorem pass_run (lib : Filters c.p) (h : Task c p S N P m X a src dst) (room : 219 ≤ free)
    (he : (S.sampleCodec hw).get m (a+3) = ω) (cut side : Bool) (off : Nat) {Y : Group n}
    (hy : X.filter (fun i => Asm.judgePred S P z ω cut side i) = Y)
    (cap : off+Y.card ≤ X.card) :
    ∃ t k, Returns c free collectFn
      [word w p,word w src,word w X.card,word w (dst+off),word w z.val,word w a,flag w cut,flag w side]
      m (word w Y.card) t (passWork d S.k X.card) 219 k ∧
      Changes p d m t (span (dst+off) Y.card) ∧ Packed t (dst+off) (ids Y) := by
  have eq : (ids X).filter (Asm.judgePred S P z ω cut side) = ids Y := by
    rw [Asm.ids_filter,hy]
  obtain ⟨_,lo,hi,hi',sep⟩ := h.zone.seg
  obtain ⟨t,k,run,f,out⟩ := collect_loop lib h.toBuilder room h.zone.upper he z cut side
    (ids X) h.input 0 none none none (dst := dst+off) (by omega) (by rw [ids_length]; omega)
    (by rw [eq,ids_length]; omega) (by rw [eq,ids_length,ids_length]; omega)
  rw [eq,ids_length,ids_length,zero_add] at run
  rw [eq,ids_length] at f
  rw [eq] at out
  refine ⟨t,k,?_,f,out⟩
  apply Run.weaken
  · run_pure
    exact run
  · unfold passWork; run_cost
  · decide
  · omega

theorem Task.preserve (h : Task c p S N P m X a src dst)
    (he : (S.sampleCodec hw).get m (a+3) = ω)
    (f : Changes p d m t (span (dst+off) len)) (cap : off+len ≤ X.card) :
    Task c p S N P t X a src dst ∧ (S.sampleCodec hw).get t (a+3) = ω ∧
    Changes p d m t (patch d S.k a dst X.card) := by
  have g := f.mono (B := patch d S.k a dst X.card) (by unfold patch span; omega)
  have lo := h.zone.seg.low'
  have b := h.zone.upper
  have := h.keep
  unfold stride at b
  exact ⟨h.after g,(Codec.agrees _ (fun i _ _ =>
    f.atLow h.fit (by omega) (by unfold span; omega))).trans he,g⟩

end NormANN.Source.Build
