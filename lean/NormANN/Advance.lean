import NormANN.Overwrite
namespace NormANN.Asm
open WordRam Exp Wide
set_option maxRecDepth 4096

def advanceCode := retryCode.seq (branch (var 121) applyStep (assign 92 0))
def advanceTime (d u : ℕ) := retryTime d u + (1+(duration d 1+duration d 1))
def stepResult (m : Store w) (b : ℕ) (acc : SmallVec w d) (out : Option (SmallVec w d)) :=
  match out with
  | none => m.loc 92 = 0
  | some g => m.loc 92 ≠ 0 ∧ HoldsArray m b g ∧ HoldsArray m (b+d) acc

variable {m : Store w} {c : Context d w} {S : Setup d} {N : John d} {x z v : Tuple d}
    {j : Fin (levels d)}

theorem Active.next (h : Active c m S N x z b j v) (ω : (chosen d S.k).Block d)
    {y : SmallVec w d}
    (he : advance (word w w) (digits d S.k) (costFn w S x z j) (bits w v) ω = some y) :
    ∃ t, Box 2 (IntMap.lift (IntMap.U (digits d S.k)) t) ∧ bits w t = y := by
  let u := digits d S.k
  let val := normalize S.oracle (32*u) S.B S.R (x-z)
  have hd := domain_of_setup h.valid h.cap (x-z) j
  have hn : Rep u 40 (den w S x z) val.2 :=
    normal_eq h.cap h.valid.ha h.toInputs.dim h.toInputs.rep h.bw
      (radius_bound h.valid.hd h.valid.hk) h.valid.pos
  have hx (i : Fin d) : Rep u 34 (normalized w u x z i) (val.1 i) := by
    rw [normalized,factor_eq h.cap (by decide),powW]
    exact (h.toInputs.rep i).times (Mag.pow2 u 32)
  have ha := hd.advance_eq hx hn h.inside ω
  rw [costFn,ha,Option.map_eq_some_iff] at he
  obtain ⟨t,ht,hv⟩ := he
  exact ⟨_,step_box ht,hv⟩

theorem advance_run (h : Active c m S N x z b j v) {acc : SmallVec w d} (hs : HoldsArray m (b+d) acc)
    (ω : (chosen d S.k).Block d) (hd : Draws (u := digits d S.k) m a ω)
    (ha : a+d*(20*digits d S.k) ≤ b) (hp : m.loc 90 = word w a) (hz : m.loc 92 ≠ 0) :
    let u := digits d S.k
    ∃ t, Run c advanceCode m t (advanceTime d u) (retryCalls d u) ∧ Front m t 92 b ∧
      stepResult t b (acc+bits w v) (advance (word w w) u (costFn w S x z j) (bits w v) ω) := by
  let u := digits d S.k
  let f := attempt (word w w) u (costFn w S x z j) (bits w v)
  obtain ⟨s,hr,hk,he⟩ := block_run h ω hd ha hp
  change Output s b (firstSome f (20*u) ω) at he
  change ∃ t, Run c advanceCode m t _ _ ∧ _ ∧
    stepResult t b _ ((firstSome f (20*u) ω).map (project (word w w) u (bits w v)))
  cases ho : firstSome f (20*u) ω with
  | none =>
    rw [ho] at he
    have hs' := Run.set c s 92 0 0 (by decide) rfl
    have ht := Run.no (x := var 121) (a := applyStep) (by decide) he hs'
    have run := hr.seq ht
    exact ⟨_,run.weaken (by unfold advanceTime duration; omega),
      (hk.mono (by decide : 92 ≤ 110) (by omega : b ≤ b+2*d)).save 92 _ (by decide),Store.here ..⟩
  | some g =>
    rw [ho] at he
    have h' := h.frame hk (by decide) (by omega)
    obtain ⟨t,ht,hg,hx,hacc⟩ := apply_run h'.ready h'.toLayout h'.vec (hs.frame hk (by omega)) he.2
    have hb := Run.yes (x := var 121) (b := Asm.assign 92 0) (by decide) he.1 ht
    have run := hr.seq hb
    have hf := (hk.mono (by decide : 100 ≤ 110) (by omega : b ≤ b+2*d)).trans hg le_rfl le_rfl
    exact ⟨_,run,hf.mono (by decide) le_rfl,by rw [hf.loc _ (by decide)]; exact hz,hx,hacc⟩

end NormANN.Asm
