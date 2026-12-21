import NormANN.Codec
namespace NormANN
open WordRam
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2000

def sampleWords (d k : ℕ) :=
  levels d * ((base d k)^14 * (20*digits d k * (d*1))) + levels d*d*1
def randomWords (n d k : ℕ) :=
  copies n k * (height n * (trialCap k * (1+sampleWords d k)))

noncomputable section
namespace Setup
variable (S : Setup d)

def sampleCodec (hw : 10*digits d S.k ≤ w) : Codec w S.Coins (sampleWords d S.k) :=
  let a := (Codec.single hw).rename
    (finCongr (show 2^(10*digits d S.k) = (chosen d S.k).P by
      simp only [chosen,config]; rw [Nat.mul_comm,pow_mul]))
  let b := (Codec.single (show 4*digits d S.k ≤ w by omega)).rename
    (finCongr (show 2^(4*digits d S.k) = bins d S.k by
      rw [bins,base,Nat.mul_comm,pow_mul]))
  ((((a.many d).many (chosen d S.k).retries).many (chosen d S.k).T).many (levels d)).pair
    (b.array finProdFinEquiv)

def forestCodec (hw : 10*digits d S.k ≤ w) (hn : Nat.clog 2 n ≤ w) :
    Codec w (S.Randomness n) (randomWords n d S.k) :=
  ((((Codec.single hn).pair (S.sampleCodec hw)).many (trialCap S.k)).many (height n)).many
    (copies n S.k)

theorem sample_read (hw : 10*digits d S.k ≤ w) (mem : ℕ → Word w) (b : ℕ) :
    let v := (S.sampleCodec hw).read mem b
    let T := (chosen d S.k).T
    let J := (chosen d S.k).retries
    (∀ l t j i, (v.1 l t j i).val =
      (mem (b+(T*(J*d))*l.val+J*d*t.val+d*j.val+i.val)).toNat % (chosen d S.k).P) ∧
    (∀ i, (v.2 i).val =
      (mem (b+(levels d)*(T*(J*d))+(i.2.val+d*i.1.val))).toNat % bins d S.k) := by
  simp only [sampleCodec,Codec.pair_read,Codec.many,Codec.array_read,Equiv.refl_apply,
    finProdFinEquiv_apply_val,Nat.mul_one,Nat.one_mul]
  constructor
  · intro l t j i
    change _ % (2^(10*digits d S.k)) = _
    simp only [chosen,config,← pow_mul,Nat.mul_comm 10 (digits d S.k)]
    rfl
  · intro i
    change _ % (2^(4*digits d S.k)) = _
    simp only [bins,base,← pow_mul,Nat.mul_comm 4 (digits d S.k)]
    rfl

theorem forest_read (hw : 10*digits d S.k ≤ w) (hn : Nat.clog 2 n ≤ w)
    (mem : ℕ → Word w) (i : Fin (copies n S.k)) (t : Fin (height n)) (j : Fin (trialCap S.k)) :
    let v := (S.forestCodec hw hn).read mem 0 i t j
    let len := 1+sampleWords d S.k
    let a := height n*(trialCap S.k*len)*i.val + trialCap S.k*len*t.val + len*j.val
    v.1.val = (mem a).toNat % 2^Nat.clog 2 n ∧ v.2 = (S.sampleCodec hw).read mem (a+1) := by
  simp only [forestCodec,Codec.many,Codec.array_read,Equiv.refl_apply,Codec.pair_read,
    Codec.single_read,zero_add,and_self]

variable {S} {N : John d}
def answer (S : Setup d) (hw : 10*digits d S.k ≤ w) (hn : Nat.clog 2 n ≤ w)
    (P : Fin n → Tuple d) (ρ : RandomMemory w) (q : Tuple d) :=
  S.query P q (S.build P ((S.forestCodec hw hn).get ρ 0))

theorem Valid.answers_ram (h : S.Valid N) (hw : 10*digits d S.k ≤ w)
    (hn : Nat.clog 2 n ≤ w) (fit : randomWords n d S.k < 2^w)
    (P : Fin n → Tuple d) :
    (∀ ρ q i, S.answer hw hn P ρ q = some i → N (S.point q - S.point (P i)) ≤ 5*S.R) ∧
    (∀ q, (∃ i, N (S.point q - S.point (P i)) ≤ 1) →
      99/100 ≤ FiniteProbability.probability (fun ρ => (S.answer hw hn P ρ q).isSome)) := by
  refine ⟨fun _ q i => h.forest_sound P q _ i,?_⟩
  rintro q ⟨i,hi⟩
  let E := fun u => (S.query P q (S.build P u)).isSome = true
  have law := (S.forestCodec hw hn).uniform (b := 0) (by simpa using! fit)
    (fun u => if E u then 1 else 0)
  rw [FiniteProbability.mean_indicator E,FiniteProbability.mean_indicator] at law
  exact (h.complete P q i hi).trans law.ge

end Setup
end
end NormANN
