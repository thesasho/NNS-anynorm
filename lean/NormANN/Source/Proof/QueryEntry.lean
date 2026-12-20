import NormANN.Source.Proof.Lookup
import NormANN.Source.Proof.World

namespace NormANN.Source.Query
open WordRam RamLang Port Arithmetic Distance
open Solver (Problem livePaint)
open scoped Classical

set_option maxHeartbeats 2500000
set_option maxRecDepth 24000

def entryWork (s : Shape) := Sizing.work s + forestWork s.n s.d s.k + 100

theorem query_time (s : Shape) : Adapter.overhead s false + entryWork s ≤ s.work := by
  have big := s.scale.big
  have pos : 0 < s.W := by omega
  have hr := s.round_pos
  have pw : Solver.work s.d (digits s.d s.k) ≤ s.W^21 :=
    (Solver.numerical_time s.hd s.hk1).2.2
  have hl : 1 ≤ height s.n := by unfold height; omega
  have hw : 65536 ≤ s.W^21 := big.trans (Nat.le_pow (by decide))
  have price : hopWork s.d s.k + 4 ≤ 2*s.W^21 := by unfold hopWork; omega
  have ht : oneTree s.n s.d s.k ≤ height s.n*s.W^22 := by
    have hm := Nat.mul_le_mul price (by omega : height s.n+1 ≤ 2*height s.n)
    rw [show 2*s.W^21*(2*height s.n) = 4*(height s.n*s.W^21) by ring] at hm
    have hb := Nat.mul_le_mul_left (height s.n) (s.scale.absorb (i := 21))
    rw [show height s.n * (16*s.W^21) = 16*(height s.n*s.W^21) by ring,
      show 21+1=22 by decide] at hb
    have := Nat.le_mul_of_pos_left (s.W^21) hl
    unfold oneTree pathWork
    omega
  have forest := Nat.mul_le_mul_right (copies s.n s.k) ht
  rw [mul_comm (height _ * _) (copies _ _),← mul_assoc] at forest
  change _ ≤ s.rounds*s.W^22 at forest
  have start := (Adapter.startup_bound s).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by decide : 4 ≤ 22)))
  have absorb := Nat.mul_le_mul_left s.rounds (s.scale.absorb (i := 22))
  rw [show s.rounds*(16*s.W^22) = 16*(s.rounds*s.W^22) by ring,
    show 22+1=23 by decide] at absorb
  apply le_trans _ (Nat.mul_le_mul_left s.rounds (Nat.pow_le_pow_right pos (by decide : 23 ≤ 128)))
  change 33 + (Sizing.work s + (oneTree s.n s.d s.k*copies s.n s.k+40)+100) ≤ _
  omega

variable {s : Shape} {a : Tuple s.d → ℤ} {N : John s.d} {P : Fin s.n → Tuple s.d}
    {m : DataMemory s.w} {q : Tuple s.d} {free : Nat}

theorem entry_run (hs : s.Room) (ha : Accurate N (oracleBits s.d s.k) a) (hp : s.Legal P)
    (ρ : RandomMemory s.w) (h : Adapter.Prepared s false m)
    {idx : (s.setup a).Index s.n}
    (hi : Asm.Indexed (Codec.raw m) (s.setup a) (s.room_facts hs).1 P idx)
    (depth : ∀ i, (idx i).depth ≤ height s.n)
    (hq : InBox (2*s.B) q) (hx : containsPoint m s.keep q) (room : 234 ≤ free) :
    let c := Adapter.world queryTable false queryStack hs a ρ
    ∃ t count, Returns c free entryFn [word s.w (Adapter.context s false)] m
      (answer s.w ((s.setup a).query P q idx)) t (entryWork s) 234 count := by
  intro c
  let p := Adapter.context s false
  let z := word s.w
  let mem := Sizing.writeFields (z p) 5 (Sizing.fields s) m
  have input : Sizing.Inputs s (z p) m := h.1
  have ar : Arena c p := Adapter.arena _ _ (by decide) hs a ρ
  have fit := ar.fit
  have prot := ar.protect
  have hf : p+5+(Sizing.fields s).length ≤ modulus s.w := by
    rw [show (Sizing.fields s).length = 9 from rfl]; omega
  have ready : Sizing.Ready s p mem := Sizing.initialized input (by omega)
  have base : s.keep+4*s.d ≤ p-4*s.d := by simp [p,Adapter.context,Adapter.vectors]
  have live (i : Nat) (low : i < s.keep+4*s.d) : mem (z i) = m (z i) :=
    Sizing.writeFields_frame _ _ hf (.inl (by rw [word_toNat_of_lt (by omega)]; omega))
  have placed := hi.frame (out := Codec.raw mem) (fun i lo =>
    live i (by change i < s.keep at lo; omega))
  have records : Records c p (s.setup a) N P mem :=
    Adapter.records _ false (by decide) hs ha hp ρ ready placed.1
  have query : Input c p (s.setup a) N P q mem :=
    ⟨records,⟨base,fun i j => (live (s.keep+4*i.val+j.val) (by omega)).trans (hx i j)⟩,hq⟩
  have init : Returns c (free-57) Sizing.retainedSize [z p] m (z s.keep) mem (Sizing.work s) 8 := by
    obtain ⟨_,_,_,i,j,ev,⟨rfl,rfl,rfl⟩,ht,hb⟩ :=
      Sizing.contract (free := free-57) library.toLibrary hs c.e input (by omega)
    have := ar.words
    have := ar.stack
    refine ⟨_,i,j,ev,Sizing.safe (by omega) (by omega) ?_ (by omega),ht,hb,?_⟩
    · change (Adapter.limits s false).words ≤ _
      rw [Adapter.words]; exact (Adapter.fits s false hs).le
    · rw [requests_ordinary]; rfl
  obtain ⟨t,k,lookup,_⟩ := lookup_run (c := c) (free := free-10) library query (by omega)
    placed depth (Adapter.n_fit s hs) (Adapter.copies_fit s hs)
    (ready.derived ⟨4,by simp [Sizing.fields]⟩) (ready.derived ⟨7,by simp [Sizing.fields]⟩)
  refine ⟨t,k,?_⟩
  have lib : Routines c.p := library
  apply Run.weaken
  · invoke_fn lib.sizing from_lib lib with_frame 57 using init
    run_math (word_add _ _)
    run_read (ar.read (x := p+1) (by omega)) eqn records.params.dim
    run_math (word_mul _ _)
    run_read (ar.read (x := p) (by omega)) eqn ready.n
    run_math (word_mul _ _)
    invoke_fn lib.lookupFn from_lib lib with_frame 10 using lookup
    exact Run.pure (.ret rfl)
  · change 14+Sizing.work s+(6+(5+(6+(5+(7+(22+forestWork s.n s.d s.k+8)))))) ≤ _
    unfold entryWork
    omega
  · decide
  · omega

end NormANN.Source.Query
