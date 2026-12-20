import NormANN.Source.Proof.InitIds
import NormANN.TreeStart


namespace NormANN.Source.Build
open WordRam RamLang Port Arithmetic Distance
open Solver (Problem livePaint)
open Asm (Zone Segment ids ids_length span footprint capacity arena)
open scoped Classical

set_option maxHeartbeats 3000000
set_option maxRecDepth 26000

open Asm (treeRand end_of_tree root_zone blockSpan stride_min)
variable {c : Context d w} {p a src dst free : Nat} {m t u : DataMemory w}
    {S : Setup d} {P : Fin n → Tuple d} {N : John d} {X : Group n}
    {hw : 10*digits d S.k ≤ w} {z : Fin n} {ω : S.Coins}

theorem tree_random (h : Builder c p S N P m) (hw : 10*digits d S.k ≤ w)
    (hn : Nat.clog 2 n ≤ w) (i : Fin (copies n S.k)) :
    Layered c S (treeRand n d S.k i.val) ((S.forestCodec hw hn).get c.e.ρ 0 i) := by
  intro t j
  obtain ⟨bits,seed⟩ := S.forest_read hw hn (Codec.raw c.e.ρ) i t j
  refine ⟨?_,bits,hw,seed.symm⟩
  rw [h.rand]
  have hj := Nat.mul_le_mul_left (drawSpan d S.k) j.isLt
  have ht := Nat.mul_le_mul_left (blockSpan d S.k) t.isLt
  have hi := Nat.mul_le_mul_left (height n * blockSpan d S.k) i.isLt
  rw [Nat.mul_succ, mul_comm (drawSpan d S.k) (trialCap S.k)] at hj
  rw [Nat.mul_succ, mul_comm (blockSpan d S.k) (height n)] at ht
  rw [Nat.mul_succ, mul_comm (height n * blockSpan d S.k) (copies n S.k)] at hi
  change _ ≤ blockSpan d S.k at hj
  change _ ≤ randomWords n d S.k at hi
  unfold treeRand; omega


def treeWork (n d k : Nat) := initWork n + growWork d k n (height n) + 500

theorem tree_run (lib : Routines c.p) (h : Builder c p S N P m) (room : 308 ≤ free)
    (hn : 0 < n) (hw : 10*digits d S.k ≤ w) (hl : Nat.clog 2 n ≤ w) (i : Fin (copies n S.k)) :
    let idx := S.build P ((S.forestCodec hw hl).get c.e.ρ 0)
    let a := root n d S.k i.val
    ∃ t k, Returns c free treeFn [word w p,word w (retained n d S.k),word w i.val] m
      0 t (treeWork n d S.k) 308 k ∧ Builder c p S N P t ∧
      (∀ x, x < a → t (word w x) = m (word w x)) ∧
      Asm.Placed (Codec.raw t) S hw (a+treeWords n d S.k) n a (idx i) := by
  intro idx a
  let b := retained n d S.k
  let j := treeRand n d S.k i.val
  have zone : Zone n d S.k a b (b+n) n := root_zone i h.valid.hd hn
  have fit : a+5 ≤ b := (Nat.add_le_add_left (stride_min _ _ h.valid.hd) _).trans zone.upper
  have keep : b ≤ p-4*d := h.keep
  have := h.fit
  have := zone.seg.end1
  have := h.top
  obtain ⟨s,init,f,idsAt⟩ := init_run (free := free-6) h
  let u := queued s a b (b+n) n j 0
  have enqueue := enqueue_run h (free := free-12) (u := s) (a := a) (src := b) (dst := b+n)
    (len := n) (j := j) (next := 0) (by omega)
  have g : Changes p d s u (span a 5) := put_frame [b,b+n,n,j,0] (by change a+5 ≤ _; omega)
  have cap := (stride_min d S.k h.valid.hd).trans (Asm.cap_ge d S.k n)
  have fg : Changes p d m u (footprint d S.k a b (b+n) n) :=
    (f.mono (fun _ e => .inr (.inl e))).trans (g.mono (by unfold footprint span; omega))
  have hc : (Finset.univ : Group n).card = n := by simp
  have q : Queued c p S N P u Finset.univ a b (b+n) j 0 := by
    refine ⟨⟨h.subtree zone fg,by rw [hc]; exact zone,idsAt.frame ?_⟩,?_⟩
    · intro x lo hi
      rw [ids_length,hc] at hi
      change b ≤ x at lo
      change x < b+n at hi
      exact g.atLow h.fit (i := x) (by omega) (by unfold span; omega)
    · rw [hc]; exact job_at (by omega)
  obtain ⟨t,step,wr,placed⟩ := grow_run (free := free-4) lib.tree q (by omega) hw _
    (tree_random h hw hl i) (by rw [hc]; exact enough n)
  rw [hc] at step wr placed
  obtain ⟨k,run⟩ := step (traversal_end t)
  have changes := fg.trans wr
  have limit : capacity d S.k n ≤ treeWords n d S.k :=
    Nat.mul_le_mul_left _ (by unfold Asm.quota; split <;> omega)
  refine ⟨t,k,?_,h.subtree zone changes,fun x _ =>
    changes.atLow h.fit (by omega) (by unfold footprint span; omega),
    placed.frame (Nat.add_le_add_left limit _) (fun _ _ _ => rfl)⟩
  apply Run.weaken
  · run_read (h.arena.read (x := p) (by omega)) eqn h.count
    run_math (word_add _ _)
    run_read (h.arena.read (x := p+1) (by omega)) eqn h.params.dim
    run_math (word_mul _ _)
    run_math (word_mul _ _)
    run_math (word_add _ _)
    run_read (h.arena.read (x := p+12) (by omega)) eqn h.treeAt
    run_math (word_mul _ _)
    run_math (word_add _ _)
    run_math (word_add _ _)
    run_read (h.arena.read (x := p+10) (by omega)) eqn h.trials
    run_math (word_add _ _)
    run_read (h.arena.read (x := p+11) (by omega)) eqn h.sample
    run_math (word_add _ _)
    run_math (word_mul _ _)
    run_math (word_add _ _)
    run_read (h.arena.read (x := p+8) (by omega)) eqn h.heightAt
    run_math (word_mul _ _)
    run_math (word_mul _ _)
    invoke_fn lib.initFn from_lib lib with_frame 6 using init
    run_math (word_add _ _)
    invoke_fn lib.enqueue from_lib lib with_frame 12 using enqueue
    invoke_fn lib.grow from_lib lib with_frame 4 using run
    exact Run.pure (.ret rfl)
  · unfold treeWork; run_cost
  · decide
  · omega

end NormANN.Source.Build
