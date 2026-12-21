import NormANN.Source.Proof.Counters
import NormANN.Range
import NormANN.Source.Compiler.PortDerive

namespace NormANN.Source.Sizing
open WordRam RamLang Port
set_option maxRecDepth 12000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 3000000

variable {p : Port.Program} {e : Port.Env d w} {free : Nat} {m : DataMemory w}

private theorem clog_log (hk : 1 ≤ k) : Nat.clog 2 (k+1) = k.log2+1 := by
  have hp := Nat.lt_log2_self (n := k)
  have hlo := Nat.log2_lt (k := k.log2) (by omega : k ≠ 0)
  apply le_antisymm
  · exact (Nat.clog_le_iff_le_pow (by decide)).mpr hp
  · exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega)

theorem count_pred (hr : 0 < r) (hr' : r < modulus w) (hx : 1 ≤ x) (hb : x-1 < modulus w) :
    Eval p e free count.body [some (word w (x-1)),some (word w r),none] m
      (.returned (word w (Nat.clog (2^r) x))) m [] (16+18*Nat.clog (2^r) x) 0 := by
  have h := count_eval (p := p) (e := e) (free := free) (m := m) hr hr' hb
  rw [Nat.sub_add_cancel hx] at h
  exact h

variable {s : Shape}

structure Inputs (s : Shape) (ctx : Word s.w) (m : DataMemory s.w) : Prop where
  n : m ctx = word s.w s.n
  d : m (ctx+word s.w 1) = word s.w s.d
  k : m (ctx+word s.w 2) = word s.w s.k
  B : m (ctx+word s.w 3) = word s.w s.B
  width : m (ctx+word s.w 4) = word s.w s.w

def fields (s : Shape) : List Nat :=
  [s.keep,levels s.d,digits s.d s.k,height s.n,copies s.n s.k,trialCap s.k,
    sampleWords s.d s.k,treeWords s.n s.d s.k,radius s.d s.k]

def writeFields (ctx : Word w) : Nat → List Nat → DataMemory w → DataMemory w
  | _, [], m => m
  | i, x::xs, m => writeFields ctx (i+1) xs (update m (ctx + word w i) (word w x))

def stores (ctx : Word w) : Nat → List Nat → List (Access w)
  | _, [] => []
  | i, x::xs => .dataWrite (ctx + word w i) (word w x) :: stores ctx (i+1) xs

def trace (s : Shape) (ctx : Word s.w) : List (Access s.w) :=
  [.dataRead ctx (word s.w s.n),.dataRead (ctx+word s.w 1) (word s.w s.d),
   .dataRead (ctx+word s.w 2) (word s.w s.k),.dataRead (ctx+word s.w 4) (word s.w s.w)] ++
    stores ctx 5 (fields s)

def work (s : Shape) := 1024*(Nat.clog 2 s.n+s.d*s.k+1)

private theorem startup (s : Shape) (hs : s.Room) :
    4*s.d-1 < modulus s.w ∧ s.d*s.k-1 < modulus s.w ∧ s.n-1 < modulus s.w ∧
    Nat.clog 2 s.n+s.k-1 < modulus s.w ∧ s.k < modulus s.w ∧
    (Nat.clog 2 s.n+s.k-1)/s.k ≤ s.w ∧ 14*digits s.d s.k ≤ s.w := by
  have hb : s.widthBase < modulus s.w := (Nat.le_pow (a := s.widthBase) (by decide : 0 < 4099)).trans_lt (s.addresses hs)
  have hp := s.base_facts
  have hd := s.hd
  have hk := s.hk
  have hn := s.hn
  have h₂ := Nat.mul_le_mul_left s.d hk
  have bits := (Wide.cap_shape s hs).bits
  have hl := (s.room_facts hs).2.1
  have hc : Nat.clog 2 s.n ≤ s.n := (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le
  have hq : (Nat.clog 2 s.n+s.k-1)/s.k ≤ Nat.clog 2 s.n := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul s.hk1,Nat.succ_mul]
    have := Nat.le_mul_of_pos_right (Nat.clog 2 s.n) s.hk1
    omega
  have hn' : s.n+s.k ≤ s.widthBase := by
    have ht := Nat.le_mul_of_pos_right (2*s.n) hd
    have h₁ := Nat.le_mul_of_pos_right (2*s.n*s.d) s.hk1
    have h₃ : s.k ≤ s.n*s.d*s.k := Nat.le_mul_of_pos_left _ (Nat.mul_pos hn hd)
    unfold Shape.widthBase
    nlinarith
  rw [mul_assoc 2 s.d s.k] at hp
  omega

private theorem sample_eq (d k : Nat) :
    levels d * (2^(14*digits d k) * (20*digits d k*d)) + levels d*d = sampleWords d k := by
  simp [sampleWords,base,← pow_mul,mul_comm 14 (digits d k)]

theorem contract (lib : Library p) (hs : s.Room) (env : Port.Env d s.w)
    {ctx : Word s.w} {mem : DataMemory s.w} (input : Inputs s ctx mem) (room : 8 ≤ free) :
    Contract p env free retainedSize.body (some ctx :: List.replicate 54 none) mem
      (fun flow out xs => flow = .returned (word s.w s.keep) ∧
        out = writeFields ctx 5 (fields s) mem ∧ xs = ordinary d (trace s ctx)) (work s) 8 := by
  obtain ⟨h₁,h₂,h₃,h₄,hk,hq,ht⟩ := startup s hs
  have small : 3 < modulus s.w := (s.room_facts hs).2.2.1
  have hd := s.hd
  have hn := s.hn
  have hk' := s.hk1
  have hdk := Nat.mul_pos hd hk'
  have c₁ := count_pred (p := p) (e := env) (free := free-5) (m := mem)
    (by decide : 0 < 2) (by omega) (by omega) h₁
  have c₂ := count_pred (p := p) (e := env) (free := free-5) (m := mem)
    (by decide : 0 < 1) (by omega) hdk h₂
  have c₃ := count_pred (p := p) (e := env) (free := free-5) (m := mem)
    (by decide : 0 < 1) (by omega) hn h₃
  have dv := divide_eval (p := p) (e := env) (free := free-5) (m := mem) hk' hk h₄
  have pow₁ := power_eval (p := p) (e := env) (free := free-8) (m := mem) hq
  have c₄ := count_eval (p := p) (e := env) (free := free-5) (m := mem)
    (by decide : 0 < 1) (by omega) hk
  have pow₂ := power_eval (p := p) (e := env) (free := free-8) (m := mem) ht
  simp only [pow_one,clog_log hk'] at c₄
  simp only [pow_one] at c₂ c₃
  have h5 : 5 ≤ free := by omega
  apply Contract.ofEval
  · port_read input.n
    port_pure
    port_read input.d
    port_pure
    port_read input.k
    port_pure
    port_read input.width
    port_math (word_mul 4 s.d)
    port_math (word_sub _ 1 (by omega) (by omega))
    port_call₂ lib.count with_id (by rw [lib.id]; decide)
      with_args [word s.w (4*s.d-1),word s.w 2] with_room h5 using c₁
    port_math (word_add _ 1)
    port_math (word_mul s.d s.k)
    port_math (word_sub _ 1 (by omega) hdk)
    port_call₂ lib.count with_id (by rw [lib.id]; decide)
      with_args [word s.w (s.d*s.k-1),word s.w 1] with_room h5 using c₂
    port_math (word_add 30 _)
    port_math (word_sub s.n 1 (by omega) hn)
    port_call₂ lib.count with_id (by rw [lib.id]; decide)
      with_args [word s.w (s.n-1),word s.w 1] with_room h5 using c₃
    port_math (word_mul 4096 _)
    port_math (word_add _ 1)
    port_math (word_add _ s.k)
    port_math (word_sub _ 1 (by omega) (by omega))
    port_call₂ lib.divide with_id (by rw [lib.id]; decide)
      with_args [word s.w (Nat.clog 2 s.n+s.k-1),word s.w s.k] with_room h5 using dv
    port_call₂ lib.power with_id (by rw [lib.id]; decide)
      with_args [word s.w s.w,word s.w ((Nat.clog 2 s.n+s.k-1)/s.k)] with_room room using pow₁
    port_math (word_mul _ 7)
    port_call₂ lib.count with_id (by rw [lib.id]; decide)
      with_args [word s.w s.k,word s.w 1] with_room h5 using c₄
    port_math (word_add 14 _)
    port_math (word_mul 4096 _)
    port_math (word_mul 14 (digits s.d s.k))
    port_call₂ lib.power with_id (by rw [lib.id]; decide)
      with_args [word s.w s.w,word s.w (14*digits s.d s.k)] with_room room using pow₂
    port_math (word_mul 20 _)
    port_math (word_mul _ s.d)
    port_math (word_mul _ _)
    port_math (word_mul _ _)
    port_math (word_mul _ _)
    port_math ((word_add _ _).trans (congrArg (word s.w) (sample_eq s.d s.k)))
    port_math (word_add 3 _)
    port_math (word_mul 4 _)
    port_math (word_mul _ _)
    port_math (word_mul 4 _)
    port_math (word_mul _ _)
    port_math (word_mul _ _)
    port_math (word_add _ _)
    port_math (word_mul 70368744177664 _)
    port_math ((word_mul s.k s.k).trans (congrArg (word s.w) (pow_two s.k).symm))
    port_math (word_mul _ _)
    iterate 9
      port_pure
      port_store rfl
    exact .ret rfl
  · exact ⟨rfl,rfl,rfl⟩
  · have hd' := Nat.le_mul_of_pos_right s.d hk'
    have hk'' := Nat.le_mul_of_pos_left s.k hd
    have hl := levels_le s.d hd
    unfold levels at hl
    have hg : Nat.clog 2 (s.d*s.k) ≤ s.d*s.k :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le
    have hdiv := Nat.div_le_self (Nat.clog 2 s.n+s.k-1) s.k
    have hlog := Nat.log2_le_self s.k
    clear c₁ c₂ c₃ c₄ dv pow₁ pow₂ lib input
    simp only [Compiler.primitive,Compiler.arguments,Compiler.atom,Compiler.spill,Compiler.epilogue,
      List.length_append,List.length_cons,List.length_nil,Nat.reducePow,work]
    simp only [Nat.reduceAdd, Nat.add_zero, Nat.zero_add]
    have hdiv2 : (Nat.clog 2 s.n+s.k-1) / s.k ≤ Nat.clog 2 s.n+s.k := hdiv.trans (Nat.sub_le _ _)
    linarith only [hd', hk'', hl, hg, hdiv2, hlog, Nat.zero_le (s.d*s.k), Nat.zero_le (Nat.clog 2 s.n)]
  · simp only [Nat.zero_max,Nat.max_zero]
    decide

end NormANN.Source.Sizing
