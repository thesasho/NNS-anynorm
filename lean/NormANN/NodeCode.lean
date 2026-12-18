import NormANN.DrawCode
namespace NormANN.Asm
open WordRam Exp
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def nodeGuard := mux .eq (var 32) 0 (var 31) 0
def nextDraw := (assign 30 (var 30+(1+var 11))).seq (assign 31 (var 31-1))
def nodeLoop := repeatWhile nodeGuard (drawCode.seq nextDraw)
def nodeInit := (assign 30 (var 23)).seq ((assign 31 (var 10)).seq (assign 32 0))
def nodeCode := mask.seq (nodeInit.seq nodeLoop)
def nodeTime (d k r : ℕ) := (3*r+3)+(3+(trialCap k*(1+(drawTime d k r+2))+1))

def BlockAt (c : Context d w) (S : Setup d) (j : ℕ) (ω : Fin l → S.Draw n) :=
  ∀ i, RandomAt c S (j+drawSpan d S.k*i.val) (ω i)

variable {m t : Store w} {c : Context d w} {S : Setup d} {N : John d}
  {P : Fin n → Tuple d} {X : Group n}

theorem chosen_tag {r : S.Rule n} (h : SplitData m S P X a dst r) (fit : 3 < modulus w) :
    m.loc 32 ≠ 0 := by
  rw [h.tag]
  apply word_ne <;> cases r <;> simp [ruleTag] <;> omega

theorem bump_draw_run (h : Task c m S N P X a src dst) {o : Option (S.Rule n)}
    (he : Chosen m S P X a dst o) (hp : m.loc 30 = word w j) (hn : m.loc 31 = word w (l+1)) :
    ∃ t, Steps c nextDraw m t 2 ∧ Keep m t 30 ∧ t.loc 30 = word w (j+drawSpan d S.k) ∧
      t.loc 31 = word w l ∧ Chosen t S P X a dst o := by
  let s := m.set 30 (word w (j+drawSpan d S.k))
  let t := s.set 31 (word w l)
  have h1 := Run.set c m 30 (var 30+(1+var 11)) (word w (j+drawSpan d S.k)) (by decide)
    (by rw [add_eval,var_eval,hp,add_eval,nat_eval,var_eval,h.size,word_add,word_add]; rfl)
  have h2 := Run.set c s 31 (var 31-1) (word w l) (by decide) (by
    unfold s; rw [sub_eval,var_eval,Store.other _ 30 31 _ (by decide),hn,nat_eval,
      word_sub (l+1) 1 (by have := h.cap.width; exact lt_trans (by omega : 1 < w) Nat.lt_two_pow_self) (by omega),
      Nat.succ_sub_one])
  have run := h1.seq h2
  have hg (i : Slot) (hi : 32 ≤ i.val) : t.loc i = m.loc i := by
    unfold t s
    rw [Store.other _ 31 i _ (by intro he; subst i; exact (by decide : ¬32 ≤ (31:Slot).val) hi),
      Store.other _ 30 i _ (by intro he; subst i; exact (by decide : ¬32 ≤ (30:Slot).val) hi)]
  refine ⟨_,run.steps, (Keep.set m 30 _ (by decide : 30 ≤ (30:Slot).val)).save 31 _ (by decide),
    (Store.other s 31 30 _ (by decide)).trans (Store.here ..),Store.here ..,?_⟩
  cases o with
  | none => exact (hg _ (by decide)).trans he
  | some r =>
    rw [Chosen] at he ⊢
    exact ⟨(hg _ (by decide)).trans he.tag,(hg _ (by decide)).trans he.id,
      (hg _ (by decide)).trans he.left,(hg _ (by decide)).trans he.right,he.packedL,he.packedR,
      by cases r <;> exact he.seed⟩

theorem node_loop (h : Task c m S N P X a src dst) (hx : X.Nonempty)
    (hm : m.loc 25 = word w (2^Nat.clog 2 X.card)) (hp : m.loc 30 = word w j)
    (hn : m.loc 31 = word w l) (hl : l < modulus w) (hz : m.loc 32 = 0)
    (ω : Fin l → S.Draw n) (hd : BlockAt c S j ω) :
    ∃ t, Steps c nodeLoop m t (l*(1+(drawTime d S.k X.card+2))+1) ∧
      Writes m t 30 (arena n d S.k) (trialRegion d S.k a dst X.card) ∧
      Chosen t S P X a dst (firstSome (S.draw P X) l ω) := by
  induction l generalizing j m with
  | zero =>
    have he : nodeGuard.eval m = 0 := by rw [nodeGuard,mux_eq,var_eval,zero_eq,if_pos hz,var_eval,hn]; rfl
    simp only [zero_mul,zero_add,firstSome]
    exact ⟨_,(Run.stop (by decide) he).steps,(Front.refl ..).writes _,hz⟩
  | succ l ih =>
    have guard : nodeGuard.eval m ≠ 0 := by
      rw [nodeGuard,mux_eq,var_eval,zero_eq,if_pos hz,var_eval,hn]; exact word_ne (by omega) hl
    have h0 : RandomAt c S j (ω 0) := by simpa only [Fin.val_zero,mul_zero,add_zero] using hd 0
    obtain ⟨s,hs,hk,he⟩ := draw_run h hx hm hp h0
    obtain ⟨t,ht,hf,hp',hn',ho⟩ := bump_draw_run (h.frame hk (by decide)) he
      ((hk.loc _ (by decide)).trans hp) ((hk.loc _ (by decide)).trans hn)
    have hg := (hk.mono (by decide : 30 ≤ 32) (fun _ h => h)).thenFront (hf.front _) le_rfl
    rw [firstSome]
    cases eq : S.draw P X (ω 0) with
    | some r =>
      rw [eq,Chosen] at ho
      have fit : 3 < modulus w := by have := h.toBuilder.ids_fit X; have := hx.card_pos; omega
      have stop : nodeGuard.eval t = 0 := by
        rw [nodeGuard,mux_eq,var_eval,zero_eq,if_neg (chosen_tag ho fit)]
      have run := Steps.more (by decide) guard (hs.seq ht) (Run.stop (by decide) stop).steps
      exact ⟨_,run.weaken (by rw [Nat.succ_mul]; omega),hg,ho⟩
    | none =>
      rw [eq,Chosen] at ho
      have next : BlockAt c S (j+drawSpan d S.k) (fun i : Fin l => ω i.succ) := by
        intro i
        have he := hd i.succ
        rw [Fin.val_succ,Nat.mul_succ,add_comm (drawSpan _ _ * _),← add_assoc] at he
        exact he
      obtain ⟨v,hv,hg',hc⟩ := ih (h.frame hg (by decide)) ((hg.loc _ (by decide)).trans hm)
        hp' hn' (by omega) ho _ next
      have run := Steps.more (by decide) guard (hs.seq ht) hv
      exact ⟨_,run.weaken (by rw [Nat.succ_mul]; omega),hg.trans hg' le_rfl,hc⟩

theorem node_run (h : Task c m S N P X a src dst) (hx : X.Nonempty)
    (hp : m.loc 23 = word w j) (ω : S.Block n) (hd : BlockAt c S j ω) :
    ∃ t, Steps c nodeCode m t (nodeTime d S.k X.card) ∧
      Writes m t 25 (arena n d S.k) (trialRegion d S.k a dst X.card) ∧
      Chosen t S P X a dst (S.node P X ω) := by
  obtain ⟨s,hs,hk,hm⟩ := mask_run c m h.length hx.card_pos (by have := h.toBuilder.ids_fit X; omega)
  let v := s.set 30 (word w j)
  let y := v.set 31 (word w (trialCap S.k))
  let t := y.set 32 0
  have hv : Keep m v 25 := hk.save 30 _ (by decide)
  have ht : Front m t 25 (arena n d S.k) := ((hv.save 31 _ (by decide)).save 32 _ (by decide)).front _
  have h1 := Run.set c s 30 (var 23) _ (by decide) ((hk.loc _ (by decide)).trans hp)
  have h2 := Run.set c v 31 (var 10) _ (by decide) ((hv.loc _ (by decide)).trans h.trials)
  have h3 := Run.set c y 32 0 0 (by decide) rfl
  have h30 : t.loc 30 = word w j := by
    unfold t y v; rw [Store.other _ 32 30 _ (by decide),Store.other _ 31 30 _ (by decide),Store.here]
  have h31 : t.loc 31 = word w (trialCap S.k) :=
    (Store.other y 32 31 _ (by decide)).trans (Store.here ..)
  have h25 : t.loc 25 = s.loc 25 := by
    unfold t y v; rw [Store.other _ 32 25 _ (by decide),Store.other _ 31 25 _ (by decide),
      Store.other _ 30 25 _ (by decide)]
  obtain ⟨r,hr,hg,he⟩ := node_loop (h.front ht (by decide)) hx (h25.trans hm)
    h30 h31 h.trialsFit (Store.here ..) ω hd
  have run := hs.seq ((h1.seq (h2.seq h3)).steps.seq hr)
  exact ⟨_,run,(ht.writes _).trans hg (by decide),he⟩

end NormANN.Asm
