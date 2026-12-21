import NormANN.Source.Proof.Progress

namespace NormANN.Source.Build
open WordRam RamLang Port Arithmetic Distance
open Solver (Problem livePaint)
open Asm (Zone Segment ids ids_length span footprint capacity arena)
open scoped Classical

set_option maxHeartbeats 3000000
set_option maxRecDepth 26000

open Asm (blockSpan stride_min cap_ge)
variable {c : Context d w} {p a src dst free : Nat} {m t u : DataMemory w}
    {S : Setup d} {P : Fin n → Tuple d} {N : John d} {X : Group n}
    {hw : 10*digits d S.k ≤ w} {z : Fin n} {ω : S.Coins}

variable {r : S.Rule n}

theorem combine {sub : Bool → S.Tree n} (h : Builder c p S N P m)
    (zone : Zone n d S.k a src dst X.card)
    (fork : Pushed m S P X r a src dst j next)
    (fits : stride d S.k+capacity d S.k (S.child P X r false).card+
      capacity d S.k (S.child P X r true).card ≤ capacity d S.k X.card)
    (leftRun : let L := S.child P X r false
               let y := a+stride d S.k
               let z := y+capacity d S.k L.card
               Queued c p S N P m L y dst src (j+blockSpan d S.k) z →
               Built c p free m S hw (sub false) y dst src L.card z t0)
    (rightRun : let l := (S.child P X r false).card
                let R := S.child P X r true
                let z := a+stride d S.k+capacity d S.k l
                ∀ s, Queued c p S N P s R z (dst+l) (src+l) (j+blockSpan d S.k) next →
                Built c p free s S hw (sub true) z (dst+l) (src+l) R.card next t1) :
    BuiltFrom (a+stride d S.k) c p free m S hw (.fork X.card r sub) a src dst X.card next (t0+t1) := by
  let L := S.child P X r false
  let R := S.child P X r true
  let y := a+stride d S.k
  let z := y+capacity d S.k L.card
  have hs : L.card+R.card ≤ X.card := Setup.children ..
  change stride d S.k+capacity d S.k L.card + capacity d S.k R.card ≤ _ at fits
  have zl : Zone n d S.k y dst src L.card := zone.left (by omega) (by omega)
  have zr : Zone n d S.k z (dst+L.card) (src+L.card) R.card := zone.right hs fits
  have he : z+capacity d S.k R.card ≤ a+capacity d S.k X.card := by unfold z y; omega
  have h5 := stride_min d S.k h.valid.hd
  have hc := cap_ge d S.k R.card
  have hend := zone.endAt
  have hbound := h.top
  have low : retained n d S.k ≤ arena n d S.k := Nat.le_add_right ..
  have sep := zone.seg.sep
  have hdst := zone.seg.low'
  have hsrc := zone.seg.low
  obtain ⟨s,h0,g0,pl⟩ := leftRun ⟨⟨h,zl,fork.rowsL⟩,fork.left⟩
  change Changes p d m s (footprint d S.k y dst src L.card) at g0
  have hz : y+capacity d S.k L.card = z := rfl
  have keep (i : ℕ) (hi : z ≤ i) (hj : i < z+capacity d S.k R.card) : Codec.raw s i = Codec.raw m i :=
    g0.atLow h.fit (i := i) (by omega) (by unfold footprint span; omega)
  have row : Packed s (dst+L.card) (ids R) := by
    apply fork.rowsR.frame
    intro i hi hj
    rw [ids_length] at hj
    have hd := zone.seg.end2
    change dst+L.card ≤ i at hi
    change i < dst+L.card+R.card at hj
    exact g0.atLow h.fit (i := i) (by omega) (by unfold footprint span; omega)
  obtain ⟨t,h1,g1,pr⟩ := rightRun s ⟨⟨h.subtree zl g0,zr,row⟩,
    fork.right.frame (fun i hi hj => keep _ hi (by change i < z+5 at hj; omega))⟩
  change Changes p d s t (footprint d S.k z (dst+L.card) (src+L.card) R.card) at g1
  have gg : Changes p d m t (footprint d S.k a src dst X.card) := by
    have hay : a ≤ y := Nat.le_add_right ..
    exact (g0.mono (by unfold footprint span; intros; omega)).trans
      (g1.mono (by unfold footprint span; intros; omega))
  have pre (i : ℕ) (hi : i < z) : Codec.raw t i = Codec.raw s i :=
    g1.atLow h.fit (i := i) (by omega) (by unfold footprint span; omega)
  have head : Asm.Forked (Codec.raw t) S r a z := by
    apply fork.fork.frame
    intro i _ hi
    change i < y at hi
    exact (pre i (by omega)).trans (g0.atLow h.fit (i := i) (by omega) (by unfold footprint span; omega))
  refine ⟨t,h0.trans h1,gg,?_⟩
  have hy : a+stride d S.k = y := rfl
  have hay : a ≤ y := Nat.le_add_right ..
  have pl' := pl.frame (l' := a+capacity d S.k X.card) (out := Codec.raw t)
    (show z ≤ _ by omega) (fun i _ hi => pre i hi)
  cases r with
  | center i => exact .center zone.pos (by omega) head.tag head.id pl'
  | cut i ω =>
    obtain ⟨hw',seed⟩ := head.seed
    exact .cut zone.pos (by omega) head.tag head.id head.ptr seed (by omega) pl'
      (pr.frame he (fun _ _ _ => rfl))

end NormANN.Source.Build
