import NormANN.Source.Proof.CopySeed

namespace NormANN.Source.Build
open WordRam RamLang Port Arithmetic Distance
open Solver (Problem livePaint)
open Asm (Zone Segment ids ids_length span footprint capacity arena)
open scoped Classical

set_option maxHeartbeats 3000000
set_option maxRecDepth 26000

abbrev drawSpan := Asm.drawSpan

structure RandomAt (c : Context d w) (S : Setup d) (j : Nat) (v : S.Draw n) : Prop where
  bound : j+drawSpan d S.k ≤ c.l.random
  bits : v.1.val = (c.e.ρ (word w j)).toNat % 2^Nat.clog 2 n
  seed : ∃ hw, (S.sampleCodec hw).get c.e.ρ (j+1) = v.2

structure Selected (m : DataMemory w) (S : Setup d) (P : Fin n → Tuple d) (X : Group n)
    (a dst : Nat) (r : S.Rule n) : Prop extends Split m S P X a dst r where
  id : m (word w (a+2)) = word w (Asm.ruleId r).val

def drawWork (d k len : Nat) := copyWork (sampleWords d k)+chooseWork d k len+250

variable {c : Context d w} {p a src dst free : Nat} {m t u : DataMemory w}
    {S : Setup d} {P : Fin n → Tuple d} {N : John d} {X : Group n}
    {hw : 10*digits d S.k ≤ w} {z : Fin n} {ω : S.Coins}

theorem Split.select {r : S.Rule n} (h : Task c p S N P m X a src dst)
    (split : Split m S P X a dst r) :
    Selected (update m (word w (a+2)) (word w (Asm.ruleId r).val)) S P X a dst r := by
  have b := h.zone.upper
  have := h.keep
  have := h.fit
  have := h.top
  have := h.zone.seg.end2
  have := h.zone.seg.low'
  have := Setup.children P X r
  unfold stride at b
  have eq (i : Nat) (ne : i ≠ a+2) (hi : i < p-4*d) :=
    update_other m (word w (a+2)) (word w i) (word w (Asm.ruleId r).val)
      ((word_eq_iff_of_lt (by omega) (by omega)).not.mpr ne)
  refine ⟨⟨(eq a (by omega) (by omega)).trans split.left,
    (eq _ (by omega) (by omega)).trans split.right,
    split.packedL.frame ?_,split.packedR.frame ?_,?_⟩,update_same ..⟩
  · intro i l u; rw [ids_length] at u; exact eq i (by omega) (by omega)
  · intro i l u; rw [ids_length] at u; exact eq i (by omega) (by omega)
  · have seed := split.seed
    cases r with
    | center => trivial
    | cut i coins =>
      obtain ⟨hw,e⟩ := seed
      exact ⟨hw,(Codec.agrees (S.sampleCodec hw) (off := a+3) (fun j _ _ =>
        eq j (by omega) (by omega))).trans e⟩

theorem draw_run (lib : Sampling c.p) (h : Task c p S N P m X a src dst) (room : 248 ≤ free)
    (hx : X.Nonempty) {v : S.Draw n} (hd : RandomAt c S j v) :
    ∃ t k, Returns c free drawFn
      [word w p,word w src,word w X.card,word w dst,word w a,word w j,word w (2^Nat.clog 2 X.card)] m
      (tag w (S.draw P X v)) t (drawWork d S.k X.card) 248 k ∧
      Changes p d m t (patch d S.k a dst X.card) ∧
      ∀ r, S.draw P X v = some r → Selected t S P X a dst r := by
  let i := (low (Nat.clog 2 X.card) v.1).val
  have hc : X.card ≤ n := by simpa using Finset.card_le_univ X
  have fit := h.fitN
  have hf := Asm.mask_fit hx.card_pos (w := w) (by omega)
  have hi : i < modulus w := (low (Nat.clog 2 X.card) v.1).isLt.trans hf
  have div : unsignedMod (c.e.ρ (word w j)) (word w (2^Nat.clog 2 X.card)) = word w i := by
    unfold unsignedMod i low
    dsimp only
    rw [hd.bits,Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (Nat.clog_mono_right 2 hc)),word_toNat_of_lt hf]
  have test : Comparison.test .lt (word w i) (word w X.card) = decide (i < X.card) := by
    simp only [Comparison.test,word_toNat_of_lt hi,word_toNat_of_lt (by omega : X.card < modulus w)]
  have b := hd.bound
  unfold drawSpan Asm.drawSpan at b
  have rand : (word w j).toNat < c.l.random := (Nat.mod_le _ _).trans_lt (by omega)
  rw [Setup.draw,pick]
  split
  next valid =>
    change i < X.card at valid
    let z := (X.orderIsoOfFin rfl ⟨i,valid⟩).val
    have id : m (word w (src+i)) = word w z.val := h.input.get ⟨i,valid⟩
    have := h.zone.seg.end1
    have := h.top
    have := h.keep
    have := h.fit
    have upper := h.zone.upper
    unfold stride at upper
    obtain ⟨s,copy,f,out⟩ := copy_run h.toBuilder (free := free-9) (x := a+3) (y := j+1)
      (len := sampleWords d S.k) (by omega) (by omega)
    have g := f.mono (B := patch d S.k a dst X.card) (by unfold patch span stride; omega)
    obtain ⟨hw,seed⟩ := hd.seed
    have he : (S.sampleCodec hw).get s (a+3) = v.2 := by
      rw [←seed]
      unfold Codec.get Codec.read
      congr 2
      funext l
      exact out _ l.isLt
    obtain ⟨t,k,choose,frame,ok⟩ := choose_run (free := free-15) lib.filter (h.after g)
      (by omega) hx he z
    have changes := g.trans frame
    refine ⟨update t (word w (a+2)) (word w z.val),k,?_,
      changes.store (by omega) (.inl (by unfold span stride; omega)),?_⟩
    · apply Run.weaken
      · run_random rand
        run_math div
        run_stop
        apply Run.branchTrue
        · exact congrArg Except.ok (test.trans (decide_eq_true valid))
        run_math (word_add _ _)
        run_read (h.arena.read (x := src+i) (by omega)) eqn id
        run_math (word_add _ _)
        run_math (word_add _ _)
        run_math (word_add _ _)
        run_read (h.arena.read (x := p+11) (by omega)) eqn h.sample
        invoke_fn lib.copy from_lib lib with_frame 9 using copy
        invoke_fn lib.choose from_lib lib with_frame 15 using choose
        run_math (word_add _ _)
        run_write (h.write (a := a+2) (by omega)) eqn rfl
        exact Run.pure (.ret rfl)
      · unfold drawWork; run_cost
      · decide
      · omega
    · intro r eq
      obtain ⟨split,anchor⟩ := ok r eq
      have sel := split.select (h.after changes)
      rw [anchor] at sel
      exact sel
  next invalid =>
    refine ⟨m,0,?_,Changes.refl _,by simp⟩
    apply Run.weaken
    · run_random rand
      run_math div
      apply Run.seq
      · apply Run.branchFalse
        · exact congrArg Except.ok (test.trans (decide_eq_false invalid))
        exact Run.pure .skip
      exact Run.pure (.ret rfl)
    · unfold drawWork; run_cost
    all_goals decide

end NormANN.Source.Build
