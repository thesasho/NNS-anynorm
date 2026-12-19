import NormANN.Source.Proof.Color

namespace NormANN.Source.Solver
open WordRam RamLang Port Arithmetic Wide Objective
open Distance (PointAt Coords Params)

set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

def work (d u : Nat) := Distance.work d u + loopWork d u + 400
def requestsBound (d u : Nat) := 1+(2*d+1)*levels d*rounds u*(20*u)

def livePaint (p d i : Nat) := (i < p-4*d ∨ p ≤ i) ∧ (i < p+14 ∨ p+34 ≤ i)

/-- Shared assumptions carried by every caller of the numerical code. -/
structure Problem (c : Context d w) (p : Nat) (S : Setup d) (N : John d) : Prop where
  arena : Arena c p
  valid : S.Valid N
  cap : Cap w (digits d S.k)
  oracle : c.e.oracle = S.oracle
  bits : c.e.bits = 32*digits d S.k
  bw : S.B ≤ w

variable {c : Context d w} {p x y free u level draw : Nat} {m t : DataMemory w}
    {X Y : Coords d w} {a : Digits w}
variable {v g acc : SmallVec w d} {z : Tuple d} {N : John d} {V : Tuple d × ℤ}

variable {S : Setup d} {q₀ : Tuple d}

theorem Problem.legal (h : Problem c p S N) : Distance.Legal c N (digits d S.k) S.B S.R :=
  ⟨h.cap,h.bits,by unfold IntMap.W; exact_mod_cast (scale_base h.valid.hd h.valid.hk).dim_le,
    h.bw,radius_bound h.valid.hd h.valid.hk,h.valid.pos,by rw [h.oracle]; exact h.valid.ha⟩

def denom (w : Nat) (S : Setup d) (z q₀ : Tuple d) :=
  normal (word w w) (word w S.B) (word w S.R) (digits d S.k) S.oracle
    (difference (word w w) (Distance.coords w z) (Distance.coords w q₀))

theorem paint_run (lib : Library c.p) (h : Problem c p S N) (room : 170 ≤ free)
    (hp : Params d (digits d S.k) S.B S.R p m) (lev : m (word w (p+6)) = word w (levels d))
    (hx : PointAt p m x (Distance.coords w z)) (hy : PointAt p m y (Distance.coords w q₀))
    (hz : InBox (2*S.B) z) (hq : InBox (2*S.B) q₀) {coins : S.Coins}
    (seed : Seed p m b (digits d S.k) coins.1 (fun i j => coins.2 (i,j))) :
    ∃ t k, Returns c free paintFn [word w p,word w x,word w y,word w b] m
      (flag w (S.paint q₀ coins z)) t (work d (digits d S.k)) 170 k ∧
      k ≤ requestsBound d (digits d S.k) ∧ Keeps m t (livePaint p d) := by
  let u := digits d S.k
  let V := NormANN.normalize S.oracle (32*u) S.B S.R (z-q₀)
  let X := Distance.coords w z
  let Y := Distance.coords w q₀
  let a := denom w S z q₀
  let r : Thresholds d u := fun i j => coins.2 (i,j)
  have := h.arena.fit
  have fit : p ≤ modulus w := by omega
  obtain ⟨s,init,den,frame⟩ := Distance.normalize_run (free := free-10) lib.distance h.arena
    (by omega) hx hy hp h.bits (by have := h.cap.bits; omega) (h.legal.grid hz hq)
  rw [h.oracle] at den
  have sep : ∀ i, i < p-4*d → Distance.live p d i := by unfold Distance.live; omega
  have param (i : Nat) (hi : i < 14) : s (word w (p+i)) = m (word w (p+i)) :=
    frame _ (by omega) (by unfold Distance.live; omega)
  have info : Input c p x y u s X Y a :=
    ⟨h.arena,h.cap,h.bits,(param 1 (by decide)).trans hp.dim,
      (param 4 (by decide)).trans hp.width,(param 7 (by decide)).trans hp.digits,
      hx.after frame sep fit,hy.after frame sep fit,den⟩
  have rep := diff_eq h.cap h.bw hz hq
  have hn (i : Fin d) : Rep u 34 (normalized u X Y i) (V.1 i) := by
    rw [normalized,factor_eq h.cap (by decide),powW]
    exact (rep i).times (Mag.pow2 u 32)
  have hd : Rep u 40 a V.2 := normal_eq h.cap h.valid.ha h.legal.dim rep h.bw
    h.legal.radius h.valid.pos
  have data (i : Fin (levels d)) : Data c p x y u i.val s X Y a N V :=
    ⟨info,by rw [h.oracle]; exact domain_of_setup h.valid h.cap (z-q₀) i,hn,hd⟩
  have live := frame.mono (Q := livePaint p d) (by unfold livePaint Distance.live; omega)
  have seeded : Seed p s b u coins.1 r := by
    refine ⟨fun i j l => (seed.tape i j l).after frame sep fit,
      fun i => ⟨(seed.cuts i).below,?_⟩,seed.size⟩
    intro j
    have below := (seed.cuts i).below
    change thresholds d u b + d*i.val + d ≤ p-4*d at below
    rw [frame _ (by omega) (sep _ (by omega))]
    exact (seed.cuts i).get j
  obtain ⟨t,k,run,bd,keep⟩ := color_run (free := free) lib info room
    ((param 6 (by decide)).trans lev) data seeded
  have color : positive (word w w) (selected u (results c u X Y a coins.1) r) =
      S.paint q₀ coins z := by
    rw [selected_eq,(Sched.batch_eq ..).1,h.oracle]
    exact color_eq h.valid h.cap h.bw z q₀ coins rep
  rw [color] at run
  refine ⟨t,1+k,?_,?_,live.trans (keep.mono (by unfold fixed livePaint; omega))⟩
  · apply Run.weaken
    · invoke_fn lib.normalizeFn from_lib lib with_frame 10 using init
      exact run
    · unfold work u
      run_cost
    · decide
    · rfl
  · apply Nat.add_le_add_left (bd.trans _) _
    unfold scaleCalls
    unfold u
    exact le_of_eq (by ring)

end NormANN.Source.Solver
