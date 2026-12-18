import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import WordRam.RandomBlocks

/-! Public statement for a static index on a word RAM. The machine sees signed integer
    tuples only through the norm port. Geometric objects occur only in specifications. -/
namespace NormANN

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

structure John (d : ℕ) where
  val : Vec d → ℝ
  upper : ∀ x, val x ≤ ‖x‖
  lower : ∀ x, ‖x‖ ≤ Real.sqrt d * val x
  nonneg : ∀ x, 0 ≤ val x
  add : ∀ x y, val (x+y) ≤ val x + val y
  smul : ∀ (a : ℝ) x, val (a • x) = |a| * val x

instance : CoeFun (John d) (fun _ => Vec d → ℝ) := ⟨John.val⟩

abbrev Tuple (d : ℕ) := Fin d → ℤ
noncomputable def vec (z : Tuple d) : Vec d := WithLp.toLp 2 (fun i => (z i : ℝ))
noncomputable def decode (B : ℕ) (z : Tuple d) : Vec d := (2^B : ℝ)⁻¹ • vec z
def InBox (b : ℕ) (z : Tuple d) := ∀ i, |z i| ≤ 2^b

def Accurate (N : John d) (b : ℕ) (oracle : Tuple d → ℤ) : Prop :=
  ∀ t, InBox b t → |(oracle t : ℝ) - N (vec t)| ≤ 1

def levels (d : ℕ) := Nat.clog 4 (4*d) + 1
def radius (d k : ℕ) := 2^46 * levels d * k^2

structure Shape where
  n : ℕ
  d : ℕ
  k : ℕ
  B : ℕ
  w : ℕ
  hn : 0 < n
  hd : 0 < d
  hk : 2 ≤ k
  hB : 0 < B
  bw : B ≤ w

open WordRam

/-! A port is a fixed code location replacing a halt by a norm request.
    It reads d signed words starting at register 0's address, replaces that
    register with the signed result, and resumes at the next instruction. -/
structure Program where
  code : WordRam.Program 16
  ports : List ℕ

abbrev Machine (w : ℕ) := State w 16

def buffer (s : Machine w) (d : ℕ) : Tuple d :=
  fun i => (s.mem (s.regs 0 + word w i.val)).toInt

def isPort (p : Program) (pc : ℕ) : Bool :=
  p.ports.contains pc && (p.code[pc]? == some .halt)

def tick (p : Program) (oracle : Tuple d → ℤ) (ρ : RandomMemory w)
    (s : Machine w) : StepResult w 16 :=
  if isPort p s.pc then .next (s.put 0 (BitVec.ofInt w (oracle (buffer s d)))) none
  else step p.code ρ s

structure Limits where
  words : ℕ
  random : ℕ
  steps : ℕ
  calls : ℕ

def Permitted (l : Limits) (protectedWords : ℕ) : Option (Access w) → Prop
  | none => True
  | some (.dataRead a _) => a.toNat < l.words
  | some (.dataWrite a _) => protectedWords ≤ a.toNat ∧ a.toNat < l.words
  | some (.randomRead a _) => a.toNat < l.random

def PortOK (b : ℕ) (oracle : Tuple d → ℤ) (s : Machine w) (words : ℕ) : Prop :=
  (s.regs 0).toNat + d ≤ words ∧ InBox b (buffer s d) ∧
  (BitVec.ofInt w (oracle (buffer s d))).toInt = oracle (buffer s d)

/-- Execution with exact charges, including the final halt. -/
inductive Exec (p : Program) (oracle : Tuple d → ℤ) (ρ : RandomMemory w)
    (b protectedWords : ℕ) (l : Limits) :
    Machine w → Machine w → ℕ → ℕ → Prop
  | halt {s} (h : tick p oracle ρ s = .halt) : Exec p oracle ρ b protectedWords l s s 1 0
  | next {s t u event m c} (h : tick p oracle ρ s = .next t event)
      (mem : Permitted l protectedWords event)
      (port : isPort p s.pc → PortOK b oracle s l.words)
      (rest : Exec p oracle ρ b protectedWords l t u m c) :
      Exec p oracle ρ b protectedWords l s u (m+1) (c + if isPort p s.pc then 1 else 0)

def Runs (p : Program) (oracle : Tuple d → ℤ) (ρ : RandomMemory w)
    (b protectedWords : ℕ) (l : Limits) (s t : Machine w) : Prop :=
  ∃ m c, Exec p oracle ρ b protectedWords l s t m c ∧ m ≤ l.steps ∧ c ≤ l.calls

/-- A sign and three little-endian words, including the endpoint 2^(2w). -/
def encoded (w : ℕ) (z : ℤ) (i : Fin 4) : Word w :=
  if i.val = 0 then word w (if z < 0 then 1 else 0)
  else word w (z.natAbs / 2^(w*(i.val-1)))

def containsPoint (mem : DataMemory w) (base : ℕ) (z : Tuple d) :=
  ∀ (i : Fin d) (j : Fin 4), mem (word w (base + 4*i.val+j.val)) = encoded w (z i) j

namespace Shape
variable (s : Shape)

def start (kept : ℕ) (mem : DataMemory s.w) : Machine s.w :=
  .initial (fun i => word s.w (match i.val with
    | 0 => s.n
    | 1 => s.d
    | 2 => s.k
    | 3 => s.B
    | 4 => s.w
    | 5 => kept
    | _ => 0)) mem

structure Budget where
  build : Limits
  kept : ℕ
  query : Limits

def Fits (bd : Budget) (bp qp : Program) : Prop :=
  let u := 2^s.w
  bp.code.size < u ∧ qp.code.size < u ∧ s.n < u ∧ s.d < u ∧ s.k < u ∧
  4*s.d*s.n ≤ bd.build.words ∧ bd.kept ≤ bd.build.words ∧ bd.build.words < u ∧
  bd.build.random ≤ u ∧ bd.kept + 4*s.d ≤ bd.query.words ∧ bd.query.words < u ∧
  bd.query.random = 0

noncomputable def close (N : John s.d) (P : Fin s.n → Tuple s.d) (q : Tuple s.d)
    (i : Fin s.n) (r : ℝ) := N (decode s.B q - decode s.B (P i)) ≤ r

def Implements (bp qp : Program) (b : ℕ) (bd : Budget) (N : John s.d)
    (oracle : Tuple s.d → ℤ) (P : Fin s.n → Tuple s.d) : Prop :=
  s.Fits bd bp qp ∧
  ∀ init : DataMemory s.w, (∀ i : Fin s.n, containsPoint init (4*s.d*i.val) (P i)) →
    ∃ answer : RandomMemory s.w → Tuple s.d → Option (Fin s.n),
      (∀ ρ, ∃ idx, Runs bp oracle ρ b 0 bd.build (s.start 0 init) idx ∧
        idx.regs 0 = word s.w bd.kept ∧
        ∀ q, InBox (2*s.B) q → ∀ mem : DataMemory s.w,
          (∀ a : Addr s.w, a.toNat < bd.kept → mem a = idx.mem a) →
          containsPoint mem bd.kept q → ∀ ρ', ∃ out,
            Runs qp oracle ρ' b bd.kept bd.query (s.start bd.kept mem) out ∧
            out.regs 0 = word s.w ((answer ρ q).elim 0 fun i => i.val+1)) ∧
      (∀ ρ q, InBox (2*s.B) q → ∀ i, answer ρ q = some i →
        s.close N P q i (5 * (radius s.d s.k : ℝ))) ∧
      (∀ q, InBox (2*s.B) q → (∃ i, s.close N P q i 1) →
        99 / 100 ≤ FiniteProbability.probability (fun ρ => (answer ρ q).isSome))

def Bounds (bd : Budget) (ε : ℝ) (C : ℕ) : Prop :=
  let poly := ((2*s.d:ℝ)*s.k)^C
  let build := (s.n:ℝ)^(1+ε)*poly
  let query := (s.n:ℝ)^ε*poly
  (bd.build.steps:ℝ) ≤ build ∧ (bd.build.words:ℝ) ≤ build ∧
  (bd.build.random:ℝ) ≤ build ∧ bd.build.calls ≤ bd.build.steps ∧
  (bd.query.steps:ℝ) ≤ query ∧ bd.query.calls ≤ bd.query.steps ∧
  (bd.query.words:ℝ) ≤ bd.kept + poly ∧
  5*(radius s.d s.k:ℝ) ≤ C * ε⁻¹^2 * Real.log (2*s.d)
end Shape

/-- One pair of finite programs for all norms, dimensions and widths. -/
def Target : Prop :=
  ∃ (bp qp : Program) (precision : ℕ → ℕ → ℕ) (budget : Shape → Shape.Budget) (C : ℕ),
    0 < C ∧ ∀ (s : Shape) (ε : ℝ), 0 < ε → ε < 1 → s.k = ⌈2/ε⌉₊ →
    C * Nat.clog 2 (2*s.n*s.d*s.k) ≤ s.w →
    let b := precision s.d s.k
    1 ≤ b ∧ b ≤ C * Nat.clog 2 (2*s.d*s.k) ∧ s.Bounds (budget s) ε C ∧
    ∀ (N : John s.d) (oracle : Tuple s.d → ℤ), Accurate N b oracle →
      ∀ P : Fin s.n → Tuple s.d, (∀ i, InBox (2*s.B) (P i)) →
        s.Implements bp qp b (budget s) N oracle P
end NormANN
