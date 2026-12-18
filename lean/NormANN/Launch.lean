import NormANN.Spill
import NormANN.Reduction
namespace NormANN
open WordRam

theorem Exec.charges {s t : Machine w} {a : Tuple d → ℤ} {ρ : RandomMemory w}
    (h : Exec p a ρ b r l s t m c) : c ≤ m := by
  induction h with
  | halt => exact Nat.zero_le _
  | next _ _ _ _ ih => split <;> omega

namespace Asm
open Exp
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def limits (s : Shape) (build : Bool) := if build then s.budget.build else s.budget.query
def prior (s : Shape) (build : Bool) := if build then 0 else s.keep

theorem enough_space (s : Shape) (build : Bool) :
    bufferBase s build + 3*s.d+s.d+256 ≤ s.space build := by
  have h := s.scale.dim
  have h' := s.scale.big
  have hl : s.W ≤ s.scratch := Nat.le_pow (by decide : 0 < 32)
  unfold bufferBase Shape.space; omega

def context (s : Shape) (hw : s.Room) (build : Bool)
    (a : Tuple s.d → ℤ) (ρ : RandomMemory s.w) : Context s.d s.w where
  a := a
  ρ := ρ
  b := oracleBits s.d s.k
  protectedWords := prior s build
  l := limits s build
  top := bufferBase s build+3*s.d+s.d
  reserved := by unfold prior bufferBase; split <;> omega
  space := by cases build <;> exact enough_space s _
  fits := by
    have h := (s.space_bound build).trans_lt (s.envelope.trans_lt (s.addresses hw))
    cases build <;> exact h

def Params (s : Shape) (build : Bool) (m : Store s.w) :=
  ∀ i : Slot, i.val ≤ 14 → m.loc i = word s.w (initialBank s build (reg i.val))

variable {s : Shape} {build : Bool} {m t : Store s.w}
theorem Params.frame (h : Params s build m) (g : Front m t k p) (hk : 15 ≤ k) :
    Params s build t := fun i hi => (g.loc _ (by omega)).trans (h i hi)

theorem Params.ready (h : Params s build m) {hw : s.Room} {a : Tuple s.d → ℤ} {ρ : RandomMemory s.w} :
    Ready (context s hw build a ρ) m (digits s.d s.k) (bufferBase s build+3*s.d) := by
  have hc := Wide.cap_shape s hw
  refine ⟨h 4 (by decide),h 1 (by decide),h 7 (by decide),h 14 (by decide),rfl,?_,?_,le_rfl,?_⟩
  · have := hc.bits
    exact lt_of_le_of_lt (by omega : 32*digits s.d s.k+2 ≤ s.w) Nat.lt_two_pow_self
  · change prior s build ≤ _
    unfold prior bufferBase; split <;> omega
  · have := hc.width; omega

theorem boot_run (s : Shape) (hw : s.Room) (build : Bool)
    (a : Tuple s.d → ℤ) (ρ : RandomMemory s.w) (mem : DataMemory s.w) :
    let c := context s hw build a ρ
    ∃ t m, RunsBlock c.toEnv (boot build) (realize (incoming s (prior s build)) mem) t (bootTime s) ∧
      Holds c m t ∧ Params s build m ∧ ∀ i, i < c.top → m.data i = mem (word s.w i) := by
  let c := context s hw build a ρ
  have hg := generate_run s hw (prior s build) mem c.toEnv
  have h0 : Plan.Valid s.w (basePlan build) (params s) := by
    cases build <;> simp [basePlan,Plan.Valid,Calc.valid]
  have h1 := Plan.run c.toEnv mem _ _ h0
  rw [base_result] at h1
  have ht : Plan.time (basePlan build) (params s) = 5 := by cases build <;> rfl
  rw [ht] at h1
  let t := realize (initialBank s build) mem
  have h2 : t.regs 15 = word s.w c.top := rfl
  obtain ⟨u,l,hr,hv,he,_,hp⟩ := spill_run c t _ (shadow_holds c t h2) 14 (by decide)
  have run := (hg.seq h1).seq hr
  refine ⟨_,_,run,hv,hp,?_⟩
  intro i hi; rw [he]; exact if_pos hi

def program (build : Bool) (body : Block) :=
  (((boot build).seq body).seq ((var 15).code 0)).assemble

theorem launch (s : Shape) (hw : s.Room) (build : Bool)
    (a : Tuple s.d → ℤ) (ρ : RandomMemory s.w) (mem : DataMemory s.w)
    (body : Block) (post : Store s.w → Prop)
    (proof : let c := context s hw build a ρ
             ∀ m, Params s build m → (∀ i, i < c.top → m.data i = mem (word s.w i)) →
             ∃ t n r, Run c body m t n r ∧ bootTime s+n*tickCost+3 ≤ c.l.steps ∧ post t) :
    ∃ out t, Runs (program build body) a ρ (oracleBits s.d s.k) (prior s build)
        (limits s build) (s.start (prior s build) mem) out ∧
      out.regs 0 = t.loc 15 ∧ post t ∧
      ∀ i, i < (context s hw build a ρ).top → out.mem (word s.w i) = t.data i := by
  let c := context s hw build a ρ
  obtain ⟨u,m,hb,hm,hp,he⟩ := boot_run s hw build a ρ mem
  obtain ⟨t,n,r,hr,ht,hpost⟩ := proof m hp he
  obtain ⟨v,hv,hg⟩ := hr hm
  obtain ⟨l,hl,hf,hval⟩ := Exp.start (x := var 15) (by decide) hg
  have run := (hb.seq hv).seq hl
  let block := ((boot build).seq body).seq ((var 15).code 0)
  have hh := run block.assemble 0 block.install
  rw [zero_add] at hh
  obtain ⟨steps,calls,exec,hcost,_⟩ := hh (Exec.halt (block.final l a ρ))
  refine ⟨_,t,⟨_,_,exec,?_,?_⟩,hval,hpost,hf.values⟩
  · change steps ≤ (context s hw build a ρ).l.steps
    change steps ≤ 1+(bootTime s+n*tickCost+2) at hcost
    omega
  · apply exec.charges.trans
    change steps ≤ 1+(bootTime s+n*tickCost+2) at hcost
    have hl' : (limits s build).calls = (context s hw build a ρ).l.steps := by cases build <;> rfl
    rw [hl']; omega

theorem launch_cost (s : Shape) (factor : ℕ) (hp : 1 ≤ factor) (hn : n ≤ factor*s.rounds*s.W^124) :
    bootTime s+n*tickCost+3 ≤ factor*s.work := by
  have hb : 65536 ≤ s.W := s.scale.big
  have hw : 0 < s.W := by omega
  have he : 2^30*(s.d*s.k) ≤ s.W := (base_le s.hd s.hk1).1
  have hh : height s.n ≤ s.rounds := Nat.le_mul_of_pos_left _ s.copy_pos
  have hr : s.rounds ≤ factor*s.rounds := Nat.le_mul_of_pos_left _ hp
  have ha := Nat.le_mul_of_pos_left s.W (Nat.mul_pos hp s.round_pos)
  have ha' := Nat.le_mul_of_pos_right (factor*s.rounds) hw
  have hg : 65536*(factor*s.rounds) ≤ factor*s.rounds*s.W := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hb
  have ht : bootTime s+3 ≤ factor*s.rounds*s.W := by
    unfold height at hh; unfold bootTime; omega
  have hc : tickCost ≤ s.W^2 := Nat.pow_le_pow_left hb 2
  have hx : n*tickCost ≤ factor*s.rounds*s.W^126 := by
    exact (Nat.mul_le_mul hn hc).trans (by rw [mul_assoc,← pow_add])
  have hy := Nat.mul_le_mul_left (factor*s.rounds) (Nat.le_pow (a := s.W) (b := 126) (by decide))
  have hz : 2*(factor*s.rounds*s.W^126) ≤ factor*s.rounds*s.W^128 := by
    rw [show 128 = 126+2 by decide,pow_add,← mul_assoc (factor*s.rounds) (s.W^126),mul_comm 2]
    exact Nat.mul_le_mul_left _ ((by decide : 2 ≤ tickCost).trans hc)
  unfold Shape.work; rw [← mul_assoc]; omega

end Asm
end NormANN
