import NormANN.WordColor
import NormANN.Polynomial
namespace NormANN.Sched
open WordRam Wide

/-- A stencil has one center and two neighbors per axis. Materialize the
    values before testing the gaps so the accepted slope reuses the values. -/
structure Cache (w d : ℕ) where
  center : Word w
  right : Vector (Word w) d
  left : Vector (Word w) d

def fill (f : SmallVec w d → Word w) (y : SmallVec w d) : Cache w d :=
  ⟨f y,Vector.ofFn (fun i => f (bump y i (word w 16))),
    Vector.ofFn (fun i => f (bump y i (-word w 16)))⟩

def decideStep (width : Word w) (c : Cache w d) : Option (SmallVec w d) :=
  if ∀ i : Fin d, gap width c.center c.right[i.val] c.left[i.val] then
    some fun i => c.right[i.val] - c.center
  else none

theorem fill_eq (width : Word w) (u : ℕ) (f : SmallVec w d → Word w) (x : SmallVec w d)
    (j : (config u).Draw d) :
    decideStep width (fill f (perturbWords width u x j)) = attempt width u f x j := by
  simp [decideStep,fill,attempt]

/-- Each step counts a stencil when its table is filled. -/
structure Stats (w d : ℕ) where
  out : Option (SmallVec w d)
  count : ℕ

def retry (width : Word w) (u : ℕ) (f : SmallVec w d → Word w) (x : SmallVec w d) :
    (n : ℕ) → (Fin n → (config u).Draw d) → Stats w d
  | 0, _ => ⟨none,0⟩
  | n+1, ω =>
    let c := fill f (perturbWords width u x (ω 0))
    match decideStep width c with
    | some g => ⟨some (project width u x g),1⟩
    | none =>
      let t := retry width u f x n (fun i => ω i.succ)
      ⟨t.out,t.count+1⟩

theorem retry_eq (width : Word w) (u : ℕ) (f : SmallVec w d → Word w) (x : SmallVec w d)
    (n : ℕ) (ω : Fin n → (config u).Draw d) :
    let t := retry width u f x n ω
    t.out = (firstSome (attempt width u f x) n ω).map (project width u x) ∧ t.count ≤ n := by
  induction n with
  | zero => exact ⟨rfl,le_rfl⟩
  | succ n ih =>
    rw [retry,fill_eq,firstSome]
    cases attempt width u f x (ω 0) with
    | some g => exact ⟨rfl,by simp⟩
    | none =>
      obtain ⟨a,b⟩ := ih (fun i => ω i.succ)
      exact ⟨a,Nat.succ_le_succ b⟩

def solve (width : Word w) (u : ℕ) (f : SmallVec w d → Word w) :
    (t : ℕ) → SmallVec w d → SmallVec w d → (Fin t → (config u).Block d) → Stats w d
  | 0, _, acc, _ => ⟨some acc,0⟩
  | t+1, x, acc, ω =>
    let r := retry width u f x (20*u) (ω 0)
    match r.out with
    | none => ⟨none,r.count⟩
    | some y =>
      let z := solve width u f t y (acc+x) (fun i => ω i.succ)
      ⟨z.out,r.count+z.count⟩

theorem solve_eq (width : Word w) (u : ℕ) (f : SmallVec w d → Word w)
    (t : ℕ) (x acc : SmallVec w d) (ω : Fin t → (config u).Block d) :
    let r := solve width u f t x acc ω
    r.out = (Wide.iterate width u f t x ω).map (acc+·) ∧ r.count ≤ t*(20*u) := by
  induction t generalizing x acc with
  | zero =>
    have h : acc+(0 : SmallVec w d) = acc := by funext i; exact BitVec.add_zero _
    simp [solve,Wide.iterate,h]
  | succ t ih =>
    have h := retry_eq width u f x (20*u) (ω 0)
    change (retry _ _ _ _ _ _).out = advance width u f x (ω 0) ∧ _ at h
    rw [solve,Wide.iterate]
    dsimp only
    rw [h.1]
    cases advance width u f x (ω 0) with
    | none =>
      refine ⟨rfl,?_⟩
      rw [Nat.succ_mul t]; exact h.2.trans (Nat.le_add_left _ _)
    | some y =>
      obtain ⟨ha,hb⟩ := ih y (acc+x) (fun i => ω i.succ)
      constructor
      · dsimp only
        rw [ha,Option.bind_some]
        cases Wide.iterate width u f t y (fun i => ω i.succ) with
        | none => rfl
        | some v =>
          simp only [Option.map_some,Option.some.injEq]
          funext i; exact BitVec.add_assoc _ _ _
      · dsimp only
        rw [Nat.succ_mul t,add_comm (t*(20*u))]
        exact Nat.add_le_add h.2 hb

def batch (width : Word w) (u : ℕ) (a : Tuple d → ℤ) (x : Point w d)
    (den : Digits w) (ω : (config u).Seed d) :=
  Vector.ofFn fun i : Fin (levels d) =>
    solve width u (objective width u i.val a x den) ((2^u)^14) 0 0 (ω i)

def result (z : Vector (Stats w d) (levels d)) : Fin (levels d) → SmallVec w d :=
  if ∃ i : Fin (levels d), z[i.val].out.isNone then 0 else fun i => z[i.val].out.getD 0

def calls (z : Vector (Stats w d) (levels d)) :=
  1+(2*d+1)*(∑ i : Fin (levels d), z[i.val].count)

theorem batch_eq (width : Word w) (u : ℕ) (a : Tuple d → ℤ) (x : Point w d)
    (den : Digits w) (ω : (config u).Seed d) :
    let z := batch width u a x den ω
    result z = allScales width u a x den ω ∧
    calls z ≤ 1+(2*d+1)*levels d*((2^u)^14)*(20*u) := by
  let z := batch width u a x den ω
  have hz (i : Fin (levels d)) :
      z[i.val].out = solveOne width u i.val a x den (ω i) ∧ z[i.val].count ≤ (2^u)^14*(20*u) := by
    have he (v : SmallVec w d) : 0+v = v := by funext i; exact BitVec.zero_add _
    simpa [z,batch,solveOne,he,show (fun x : SmallVec w d => 0+x) = id from funext he]
      using solve_eq width u (objective width u i.val a x den) ((2^u)^14) 0 0 (ω i)
  constructor
  · change result z = _
    simp only [result,allScales,fun i => (hz i).1]
  · change calls z ≤ _
    have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hz i).2)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at he
    unfold calls
    simp only [mul_assoc] at he ⊢
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ he) _

/-- Scalar slots for the input difference, normalization, iterates, running
    sum, stencil, trial vectors, port, results and per-scale counters. -/
def workspace (d : ℕ) :=
  5*d + 5 + 2*d + (2*d+1) + 3*d + d + levels d*(d+2)

/-- Work units at this layer count scalar visits. Per call budget the d
    bisections, the two passes for argument formation and squares, and
    twelve coordinate passes for scanning, perturbing, updating, testing
    and marking. Each scale and each stencil has at least one slot. -/
def visits (d u c : ℕ) := c * (d*(32*u+2) + 14*d + 1)

theorem bounds (hd : 1 ≤ d) (hk : 1 ≤ k) (width : Word w)
    (a : Tuple d → ℤ) (x : Point w d) (den : Digits w) (ω : (chosen d k).Seed d) :
    let W := base d k
    let c := calls (batch width (digits d k) a x den ω)
    c ≤ W^19 ∧ sampleWords d k ≤ W^19 ∧ workspace d ≤ W^3 ∧
    visits d (digits d k) c ≤ W^22 := by
  let W := base d k
  have h := scale_base hd hk
  have hc := (batch_eq width (digits d k) a x den ω).2.trans h.slots
  have hr := h.records
  unfold stride at hr
  have ha : 16*W^2 ≤ W^3 := h.absorb (i := 2)
  have h1 : W ≤ W^2 := Nat.le_pow (by decide)
  have hd' : d ≤ W := h.dim_le
  have hu : digits d k ≤ W := Nat.lt_two_pow_self.le
  have hb : 65536 ≤ W := h.big
  have hp : 65536*W ≤ W^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hb
  refine ⟨hc,by omega,?_,?_⟩
  · have hl : levels d*(d+2) ≤ W*(W+2) := Nat.mul_le_mul h.lev (by omega)
    rw [mul_add W,← sq] at hl
    unfold workspace
    change _ ≤ W^3
    omega
  · have hm : 32*digits d k + 2 ≤ W^2 := by omega
    have hd0 : 1024*d ≤ W := h.dim
    have hx := Nat.mul_le_mul_right (W^2) hd0
    have hn : (d*(32*digits d k+2)+14*d+1) ≤ W^3 := by
      have hy := Nat.mul_le_mul_left d hm
      rw [mul_assoc,← pow_succ' W 2] at hx
      norm_num only [Nat.reduceAdd] at hx
      omega
    exact (Nat.mul_le_mul hc hn).trans (by rw [← pow_add])

end NormANN.Sched
