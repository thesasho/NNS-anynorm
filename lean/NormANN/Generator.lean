import NormANN.Arithmetic
import NormANN.Range
import NormANN.WordGrid
namespace NormANN.Asm
open WordRam

namespace Plan
def emit : List Calc → Block
  | [] => .empty
  | c::cs => c.block.seq (emit cs)
def result : List Calc → Bank → Bank
  | [], f => f
  | c::cs, f => result cs (c.eval f)
def time : List Calc → Bank → ℕ
  | [], _ => 0
  | c::cs, f => c.work f + time cs (c.eval f)
def Valid (w : ℕ) : List Calc → Bank → Prop
  | [], _ => True
  | c::cs, f => c.valid w f ∧ Valid w cs (c.eval f)

theorem run (e : Env d w) (m : DataMemory w) (cs : List Calc) (f : Bank) (h : Valid w cs f) :
    RunsBlock e (emit cs) (realize f m) (realize (result cs f) m) (time cs f) := by
  induction cs generalizing f with
  | nil => exact RunsBlock.empty _
  | cons c cs ih =>
    rw [Valid] at h
    exact (c.sound e m f h.1).seq (ih _ h.2)
end Plan

def setup : List Calc := [
  -- L and u
  .mul 14 (.imm 4) (.reg 1), .sub 14 (.reg 14) (.imm 1), .count 2 1,
  .add 6 (.reg 15) (.imm 0),
  .mul 14 (.reg 1) (.reg 2), .sub 14 (.reg 14) (.imm 1), .count 1 30,
  .add 7 (.reg 15) (.imm 0),
  -- Height, copies, retry cap
  .sub 14 (.reg 0) (.imm 1), .count 1 0,
  .mul 8 (.reg 15) (.imm 4096), .add 8 (.reg 8) (.imm 1),
  .add 14 (.reg 15) (.reg 2), .sub 14 (.reg 14) (.imm 1), .divide,
  .pow, .mul 9 (.reg 15) (.imm 7),
  .add 14 (.reg 2) (.imm 0), .count 1 14, .mul 10 (.imm 4096) (.reg 15),
  -- Width of a seed, tree capacity and retained size
  .mul 15 (.imm 14) (.reg 7), .pow, .mul 11 (.reg 7) (.imm 20),
  .mul 11 (.reg 11) (.reg 1), .mul 11 (.reg 15) (.reg 11),
  .mul 11 (.reg 6) (.reg 11), .mul 12 (.reg 6) (.reg 1),
  .add 11 (.reg 11) (.reg 12), .add 12 (.imm 3) (.reg 11),
  .mul 12 (.reg 12) (.imm 4), .mul 12 (.reg 12) (.reg 0),
  .mul 5 (.reg 12) (.reg 9), .mul 13 (.imm 4) (.reg 1),
  .mul 13 (.reg 13) (.reg 0), .add 5 (.reg 13) (.reg 5),
  -- Radius, then clear temporaries
  .mul 13 (.reg 2) (.reg 2), .mul 13 (.reg 6) (.reg 13),
  .mul 13 (.imm (2^46)) (.reg 13), .add 14 (.imm 0) (.imm 0),
  .add 15 (.imm 0) (.imm 0)]

def incoming (s : Shape) (prior : ℕ) : Bank := fun r => match r.val with
  | 0 => s.n
  | 1 => s.d
  | 2 => s.k
  | 3 => s.B
  | 4 => s.w
  | 5 => prior
  | _ => 0

theorem start_eq (s : Shape) (prior : ℕ) (mem : DataMemory s.w) :
    s.start prior mem = (realize (incoming s prior) mem).pc 0 := rfl

def params (s : Shape) : Bank :=
  ![s.n,s.d,s.k,s.B,s.w,s.keep,levels s.d,digits s.d s.k,height s.n,copies s.n s.k,
    trialCap s.k,sampleWords s.d s.k,treeWords s.n s.d s.k,radius s.d s.k,0,0]

theorem clog_log (hk : 1 ≤ k) : Nat.clog 2 (k+1) = k.log2+1 := by
  have hp := Nat.lt_log2_self (n := k)
  have hlo := Nat.log2_lt (k := k.log2) (by omega : k ≠ 0)
  apply le_antisymm
  · exact (Nat.clog_le_iff_le_pow (by decide)).mpr hp
  · exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega)

set_option maxRecDepth 4096
set_option exponentiation.threshold 5000
set_option maxHeartbeats 1500000
theorem structure_valid (s : Shape) (prior : ℕ) (hs : s.Room) :
    Plan.Valid s.w setup (incoming s prior) := by
  simp [Plan.Valid,setup,Calc.valid,Calc.eval,read,update,incoming]
  have hi := s.addresses hs
  have h0 := s.double
  have hb : s.widthBase < modulus s.w := (Nat.le_pow (by decide : 0 < 4099)).trans_lt hi
  have hp := s.base_facts
  have hd := s.hd
  have hk := s.hk
  have hn := s.hn
  have hdk := Nat.le_mul_of_pos_right s.d s.hk1
  have h2 := Nat.mul_le_mul_left s.d hk
  have h3 := (Wide.cap_shape s hs).bits
  have h4 := (s.room_facts hs).2.1
  have hl : Nat.clog 2 s.n ≤ s.n := (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le
  have hq : (Nat.clog 2 s.n + s.k - 1)/s.k ≤ Nat.clog 2 s.n := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul s.hk1,Nat.succ_mul]
    have := Nat.le_mul_of_pos_right (Nat.clog 2 s.n) s.hk1
    omega
  unfold digits at h3
  rw [Nat.sub_add_cancel hn,Nat.sub_add_cancel (Nat.mul_pos hd s.hk1)]
  have hn' : s.n + s.k ≤ s.widthBase := by
    have ht := Nat.le_mul_of_pos_right (2*s.n) hd
    have h1 := Nat.le_mul_of_pos_right (2*s.n*s.d) s.hk1
    have h2 : s.k ≤ s.n*s.d*s.k := Nat.le_mul_of_pos_left _ (Nat.mul_pos hn hd)
    unfold Shape.widthBase
    rw [mul_assoc 2, mul_assoc 2] at h1 ⊢
    nlinarith
  rw [mul_assoc 2 s.d s.k] at hp
  omega

theorem params_eq (s : Shape) (prior : ℕ) : Plan.result setup (incoming s prior) = params s := by
  have hd : 1 ≤ 4*s.d := Nat.mul_pos (by decide) s.hd
  have he : 1 ≤ s.d*s.k := Nat.mul_pos s.hd s.hk1
  have hn : 1 ≤ s.n := s.hn
  funext i
  simp (disch := decide) only [Plan.result,setup,Calc.eval,read,update_same,update_other]
  fin_cases i <;> simp [params,incoming, base,update,levels,Shape.keep,retained,root,
    sampleWords,stride,treeWords,clog_log s.hk1,trialCap,copies,repeatUnits,height,digits,radius,
    Nat.sub_add_cancel hd,Nat.sub_add_cancel he,Nat.sub_add_cancel hn] <;> ring

theorem setup_time (s : Shape) (prior : ℕ) :
    Plan.time setup (incoming s prior) ≤ 1024*(Nat.clog 2 s.n+s.d*s.k+1) := by
  simp [setup,Plan.time,Calc.eval,Calc.work,read,incoming,update]
  have hd := s.hd
  have hn := s.hn
  have hk := s.hk1
  have hm := Nat.le_mul_of_pos_right s.d hk
  have hm' := Nat.le_mul_of_pos_left s.k hd
  have h4 := levels_le s.d hd
  unfold levels at h4
  have hg (m : ℕ) : Nat.clog 2 m ≤ m := (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le
  have hdiv := Nat.div_le_self (Nat.clog 2 s.n+s.k-1) s.k
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 4*s.d),Nat.sub_add_cancel (by omega : 1 ≤ s.d*s.k),Nat.sub_add_cancel hn]
  have := hg (s.k+1)
  have := hg (s.d*s.k)
  omega

def generate := Plan.emit setup

theorem generate_run (s : Shape) (h : s.Room) (prior : ℕ) (m : DataMemory s.w)
    (e : Env s.d s.w) :
    RunsBlock e generate (realize (incoming s prior) m) (realize (params s) m)
      (1024*(Nat.clog 2 s.n+s.d*s.k+1)) := by
  have ht := Plan.run e m setup (incoming s prior) (structure_valid s prior h)
  rw [params_eq] at ht
  exact ht.weaken (setup_time s prior)

theorem params_read (s : Shape) (h : s.Room) (r : R) :
    (word s.w (params s r)).toNat = params s r := by
  apply word_toNat_of_lt
  obtain ⟨hu,hl,ht,_,hkeep,htree⟩ := s.room_facts h
  have ha := s.addresses h
  have hf := s.envelope.trans_lt ha
  have hbase := (Nat.le_pow (a := s.widthBase) (show 0 < 4099 by decide)).trans_lt ha
  have := s.base_facts
  have hw : s.w < 2^s.w := Nat.lt_two_pow_self
  have := s.bw
  have := s.scale.lev
  have := s.scale.cap
  have hs := s.scale.records
  unfold stride at hs
  have hb := s.scale.big
  have hp : 0 < s.W := by omega
  have hk : s.W^19 < 2^s.w := (s.local_bound (by decide)).trans_lt
    ((Nat.pow_le_pow_left s.base_facts.2.1 4096).trans_lt
      ((Nat.pow_le_pow_right (by have := s.double; omega : 0 < s.widthBase)
        (by decide : 4096 ≤ 4099)).trans_lt ha))
  have hr : radius s.d s.k ≤ s.W^5 := by
    have hr' := Wide.radius_bound s.hd s.hk1
    rw [Nat.abs_cast] at hr'
    unfold IntMap.W at hr'
    exact_mod_cast hr'
  have := Nat.pow_le_pow_right hp (by decide : 5 ≤ 19)
  have := Nat.le_pow (a := s.W) (b := 19) (by decide)
  have hrnd : s.rounds < 2^s.w :=
    (Nat.le_mul_of_pos_right _ (pow_pos hp 128)).trans_lt
      ((Nat.le_mul_of_pos_left _ s.hn).trans_lt hf)
  have hcp : copies s.n s.k ≤ s.rounds := Nat.le_mul_of_pos_right _ (by unfold height; omega)
  have hht : height s.n ≤ s.rounds := Nat.le_mul_of_pos_left _ s.copy_pos
  unfold modulus
  fin_cases r <;> simp [params] <;> omega

end NormANN.Asm
