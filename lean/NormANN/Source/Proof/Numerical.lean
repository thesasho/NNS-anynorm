import NormANN.Source.Proof.Paint

namespace NormANN.Source.Port
open WordRam RamLang

/-- Set the random address bound to zero even inside a randomized Build. -/
def Context.stored (c : Context d w) := {c with l := {c.l with «random» := 0}}

variable {c : Context d w} {m t : DataMemory w} {s : Stmt} {l : Locals w} {flow : Flow w}

theorem Run.release (h : Run c.stored free s l m flow t time peak count) :
    Run c free s l m flow t time peak count := by
  obtain ⟨xs,i,j,ev,⟨sep,ok⟩,rest⟩ := h
  refine ⟨xs,i,j,ev,⟨sep,?_⟩,rest⟩
  intro event mem
  have good := ok event mem
  cases event with
  | dataRead | dataWrite => exact good
  | randomRead => exact (Nat.not_lt_zero _ good).elim

theorem Run.no_random (h : Run c.stored free s l m flow t time peak count) :
    ∃ xs i j, Eval c.p c.e free s l m flow t xs i j ∧ i ≤ time ∧ j ≤ peak ∧
      (requests xs).length = count ∧ ∀ a v, Access.randomRead a v ∉ accesses xs := by
  obtain ⟨xs,i,j,ev,⟨_,ok⟩,rest⟩ := h
  exact ⟨xs,i,j,ev,rest.1,rest.2.1,rest.2.2,fun _ _ mem => Nat.not_lt_zero _ (ok _ mem)⟩

end NormANN.Source.Port

namespace NormANN.Source.Solver
open WordRam RamLang Port Arithmetic Wide Objective
open Distance (PointAt Coords Params)

set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

theorem numerical_time (hd : 1 ≤ d) (hk : 1 ≤ k) :
    let W := base d k
    let u := digits d k
    requestsBound d u ≤ W^19 ∧ Distance.work d u ≤ work d u ∧ work d u ≤ W^21 := by
  let W := base d k
  let u := digits d k
  have h := scale_base hd hk
  have hb : 65536 ≤ W := h.big
  have hu : u ≤ W := Nat.lt_two_pow_self.le
  have hd' : d ≤ W := h.dim_le
  have hl : levels d ≤ W := h.lev
  refine ⟨h.slots,by unfold work; omega,?_⟩
  let poly (D U L : Nat) := Distance.work D U +
    ((clearWork D + 50 + iterationWork D U * W^14 + 2*marksWork D + 160 + 6)*L+6)+400
  change poly d u (levels d) ≤ W^21
  have mono : poly d u (levels d) ≤ poly W W W := by
    unfold poly Distance.work Distance.measureWork Distance.fillWork clearWork iterationWork
      retryWork retryCost attemptWork evalWork bufferWork wordWork advanceWork marksWork
    gcongr
  apply mono.trans
  unfold poly Distance.work Distance.measureWork Distance.fillWork clearWork iterationWork
    retryWork retryCost attemptWork evalWork bufferWork wordWork advanceWork marksWork
  ring_nf
  have hx (i : Nat) (hi : i ≤ 19) : W^i ≤ W^19 := Nat.pow_le_pow_right (by omega) hi
  have hl0 : 1 ≤ W^19 := one_le_pow₀ (by omega)
  have hl1 : W ≤ W^19 := Nat.le_pow (by decide)
  have hl2 := hx 2 (by decide)
  have h15 := hx 15 (by decide)
  have h16 := hx 16 (by decide)
  have h17 := hx 17 (by decide)
  have h18 := hx 18 (by decide)
  apply le_trans (b := 65536^2*W^19)
  · omega
  · exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb 2)).trans (le_of_eq (by ring))

variable {c : Context d w} {p x y free u level draw : Nat} {m t : DataMemory w}
    {X Y : Coords d w} {a : Digits w}
variable {v g acc : SmallVec w d} {z : Tuple d} {N : John d} {V : Tuple d × ℤ}

variable {S : Setup d} {other : Tuple d}

theorem Problem.stored (h : Problem c p S N) : Problem c.stored p S N :=
  ⟨⟨h.arena.fit,h.arena.words,h.arena.stack,h.arena.protect,h.arena.high,h.arena.dim⟩,
    h.valid,h.cap,h.oracle,h.bits,h.bw⟩

theorem paint_stored (lib : Library c.p) (h : Problem c p S N) (room : 170 ≤ free)
    (hp : Params d (digits d S.k) S.B S.R p m) (lev : m (word w (p+6)) = word w (levels d))
    (hx : PointAt p m x (Distance.coords w z)) (hy : PointAt p m y (Distance.coords w other))
    (hz : InBox (2*S.B) z) (hq : InBox (2*S.B) other) {coins : S.Coins}
    (hw : 10*digits d S.k ≤ w) (bound : b+sampleWords d S.k ≤ p-4*d)
    (he : (S.sampleCodec hw).get m b = coins) :
    ∃ t k, Returns c.stored free paintFn [word w p,word w x,word w y,word w b] m
      (flag w (S.paint other coins z)) t (work d (digits d S.k)) 170 k ∧
      k ≤ requestsBound d (digits d S.k) ∧ Keeps m t (livePaint p d) :=
  paint_run (c := c.stored) lib h.stored room hp lev hx hy hz hq (seed_read hw bound he)

theorem check_stored (lib : Library c.p) (h : Problem c p S N) (room : 107 ≤ free)
    (hp : Params d (digits d S.k) S.B S.R p m)
    (hx : PointAt p m x (Distance.coords w z)) (hy : PointAt p m y (Distance.coords w other))
    (hz : InBox (2*S.B) z) (hq : InBox (2*S.B) other) (ha : mult ≤ 5) :
    ∃ t b, Returns c.stored free Distance.checkFn [word w p,word w x,word w y,word w mult] m
      (flag w b) t (work d (digits d S.k)) 107 1 ∧ Keeps m t (livePaint p d) ∧
      (b = true ↔ S.dist z other ≤ mult*(S.R:ℝ)) := by
  obtain ⟨t,b,run,frame,ok⟩ := Distance.check_correct (c := c.stored) lib.distance h.stored.arena room
    hx hy hp h.stored.legal hz hq ha
  have high := (numerical_time h.valid.hd h.valid.hk).2.1
  refine ⟨t,b,run.weaken high le_rfl rfl,frame.mono (by unfold livePaint Distance.live; omega),?_⟩
  change _ ↔ estimate c.e.oracle _ _ _ _ ≤ _ at ok
  rw [h.oracle] at ok
  exact ok

end NormANN.Source.Solver
