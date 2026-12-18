# What the Lean near-neighbor theorem says

The main theorem is [`NormANN.verified`](NormANN/Finish.lean#L32). Its entire statement is [`NormANN.Target`](NormANN/Spec.lean#L162-L170). **Two fixed programs** must work for every allowed dimension, data set, norm and accurate oracle. For every preprocessing image, a returned ID must have distance at most $5R$. For each fixed legal query with a neighbor within distance one, the probability of returning an ID must be at least $99/100$. The distance, memory, time and probability requirements refer to the same executions.

Start with the [mathematical statement](#mathematical-statement). The main checks are the [quantifiers](#main-statement), the [interface between Build and Query](#what-build-and-query-must-do), the [cost model](#execution-and-charges), and the [theorem with a concrete word width](#the-theorem-at-a-chosen-width).

| Question | Lean declaration | Section |
|---|---|---|
| What is fixed before the input is known? | [`NormANN.Target`](NormANN/Spec.lean#L162-L170) | [Main statement](#main-statement) |
| What is required of the norm, oracle and points? | [`John`](NormANN/Spec.lean#L11-L17), [`Accurate`](NormANN/Spec.lean#L26-L27), [`InBox`](NormANN/Spec.lean#L24) | [Inputs and assumptions](#inputs-and-assumptions) |
| Can Build see the query? What survives between calls? | [`Shape.Implements`](NormANN/Spec.lean#L133-L148) | [Build and Query](#what-build-and-query-must-do) |
| What is sampled? | [`FiniteProbability.probability`](vendor/Probability/Finite.lean#L18), [`WordRam.RandomMemory`](vendor/WordRam/Memory.lean#L6) | [Probability](#probability-space) |
| What operations does a program have? | [`WordRam.step`](vendor/WordRam/Machine.lean#L52-L73), [`tick`](NormANN/Spec.lean#L61-L64) | [Machine](#word-ram-and-norm-port) |
| How are points, parameters and results passed? | [`encoded`](NormANN/Spec.lean#L98-L100), [`Shape.start`](NormANN/Spec.lean#L108-L116), [`Shape.Implements`](NormANN/Spec.lean#L133-L148) | [Encoding](#encoding-and-entry-state) |
| Which events and resource limits are checked? | [`Exec`](NormANN/Spec.lean#L83-L91), [`Runs`](NormANN/Spec.lean#L93-L95), [`Shape.Fits`](NormANN/Spec.lean#L123-L128) | [Execution](#execution-and-charges) |
| What does the polynomial bound mean? | [`Shape.Bounds`](NormANN/Spec.lean#L150-L158) | [Resource bounds](#public-resource-bounds) |
| Which programs, precision and space formulas are used? | [`Shape.machines`](NormANN/Finish.lean#L11-L15), [`Shape.budget`](NormANN/Arena.lean#L28-L30) | [Concrete choices](#concrete-choices) |
| What if space is measured in bits? | [`Shape.bit_space`](NormANN/BitSpace.lean#L64-L66), [`Shape.standard_width`](NormANN/BitSpace.lean#L104-L114) | [Bit space](#counting-bits) |

**Scope.** The first part expands the repository definitions needed to read `verified`, including the vendored instruction semantics and finite probability law. The second part states the concrete guarantees. The [program appendix](program-definitions.md) supplies the remaining definitions for the two named instruction arrays. Abstract trees, convergence lemmas, simulation relations and the conditional reduction belong to the proof. None is a hypothesis of `verified`.

The links give the source file and line range in this directory. Lean excerpts preserve the declaration bodies or theorem signatures. Their enclosing namespaces, imports, section variables and documentation comments are generally omitted. In particular, `s` in a `Shape` declaration denotes the shape parameter. Implicit dimensions and widths are natural numbers. `‹proof›` marks an omitted proof field in this document. Constructors, field projections, derived equality and generated pattern-matching helpers are represented by their source declarations. Lean and mathlib primitives are left as primitives.

## Mathematical statement

**Uniform choices.** There exist two finite [16-register programs](NormANN/Spec.lean#L49-L53), functions $b:\mathbb N^2\to\mathbb N$ and $\mathcal B:\mathrm{Shape}\to\mathrm{Budget}$, and a natural constant $C>0$ such that the following holds [for all instance parameters](NormANN/Spec.lean#L162-L170).

Take [shape parameters](NormANN/Spec.lean#L32-L42) $n,d,B\ge1$, any real $\varepsilon\in(0,1)$, $k=\lceil 2/\varepsilon\rceil$, and any integer
$$
w\ge\max\{B,C\lceil\log_2(2ndk)\rceil\}.
$$
Let $b_0=b(d,k)$. Require $1\le b_0\le C\lceil\log_2(2dk)\rceil$. Let $N$ be any [norm in the supplied coordinates](NormANN/Spec.lean#L11-L19) satisfying $|x|_2/\sqrt d\le N(x)\le |x|_2$. Fix **any** [integer oracle](NormANN/Spec.lean#L26-L27) $a:\mathbb Z^d\to\mathbb Z$ with $|a(t)-N(t)|\le1$ whenever $\max_j |t_j|\le 2^{b_0}$. Let
$$
G_B=\big(2^{-B}\mathbb Z\cap[-2^B,2^B]\big)^d,\qquad
R=2^{46}\big(1+\lceil\log_4(4d)\rceil\big)k^2.
$$
Here $G_B$ describes [decoded inputs](NormANN/Spec.lean#L21-L24) and $R$ is the [internal radius](NormANN/Spec.lean#L29-L30).

For every indexed $P\in G_B^n$ and every allowed encoding of it in ordinary memory, the following [execution and correctness guarantees](NormANN/Spec.lean#L133-L148) hold.

* Build halts for every random memory $\rho$. It returns the retained prefix length $K$ specified by $\mathcal B(n,d,k,B,w)$. The same prefix must support every $q\in G_B$.
* Given that prefix and the encoded query, Query halts, preserves the prefix, and returns failure or an original ID. Its answer is the same for all other memory contents and all query random images. It reads no random words. Write $A_\rho(q)$ for its logical answer, with failure denoted $\bot$.
* For every $\rho$ and every $q\in G_B$, if $A_\rho(q)=i$, then $N(q-P_i)\le5R$.
* For each fixed $q\in G_B$ with $\min_i N(q-P_i)\le1$, the probability over a [uniform build image](vendor/Probability/Finite.lean#L14-L18) that $A_\rho(q)\ne\bot$ is at least $99/100$.

Let $D=(2dk)^C$. The [resource inequalities](NormANN/Spec.lean#L150-L158) bound Build steps, ordinary words and random address range each by $n^{1+\varepsilon}D$, Query steps by $n^\varepsilon D$, and Query ordinary words by $K+D$. Each phase has a call limit at most its step limit. The [fit conditions](NormANN/Spec.lean#L123-L128) cover the code and memory regions, including $K$ within the Build space. Finally $5R\le C\varepsilon^{-2}\ln(2d)$. These are limits on individual runs. The separate [chosen-width theorem](NormANN/BitSpace.lean#L104-L114) states the space bound in bits.

## Main statement

[`NormANN.verified` · Finish.lean L32](NormANN/Finish.lean#L32) · [`NormANN.Target` · Spec.lean L162–170](NormANN/Spec.lean#L162-L170)

```lean
theorem verified : Target

def Target : Prop :=
  ∃ (bp qp : Program) (precision : ℕ → ℕ → ℕ) (budget : Shape → Shape.Budget) (C : ℕ),
    0 < C ∧ ∀ (s : Shape) (ε : ℝ), 0 < ε → ε < 1 → s.k = ⌈2/ε⌉₊ →
    C * Nat.clog 2 (2*s.n*s.d*s.k) ≤ s.w →
    let b := precision s.d s.k
    1 ≤ b ∧ b ≤ C * Nat.clog 2 (2*s.d*s.k) ∧ s.Bounds (budget s) ε C ∧
    ∀ (N : John s.d) (oracle : Tuple s.d → ℤ), Accurate N b oracle →
      ∀ P : Fin s.n → Tuple s.d, (∀ i, InBox (2*s.B) (P i)) →
        s.Implements bp qp b (budget s) N oracle P
```

Read the binders in this order.

1. **One global choice.** Choose a preprocessing program $p_B$, a query program $p_Q$, a precision function $b(d,k)$, a budget function $\mathcal B(s)$ and one positive natural constant $C$. These choices precede **all** instance parameters. The budget function may depend on the full shape. The precision function takes just $d,k$.
2. **Any compatible shape and exponent.** For every [`Shape`](NormANN/Spec.lean#L32-L42) $s=(n,d,k,B,w)$ and every real $0<\varepsilon<1$ satisfying
   $$
   k=\lceil 2/\varepsilon\rceil,\qquad
   C\lceil\log_2(2ndk)\rceil\le w,
   $$
   require $1\le b(d,k)\le C\lceil\log_2(2dk)\rceil$ and [`Shape.Bounds`](NormANN/Spec.lean#L150-L158) for $\mathcal B(s),\varepsilon,C$. The same $C$ controls the width hypothesis, precision ceiling, polynomial exponent and approximation inequality.
3. **Any norm and oracle.** For every [`John`](NormANN/Spec.lean#L11-L17) $N$ and every total integer-valued function $a$ satisfying [`Accurate`](NormANN/Spec.lean#L26-L27) at that precision, consider every ordered input $P$ of $n$ points in the specified box.
4. **Actual executions.** Require [`Shape.Implements`](NormANN/Spec.lean#L133-L148) for these programs, this budget, $N,a,P$. The quantifiers over memory, randomness and queries occur inside that predicate.

The scale of the search problem is fixed at one. There is no radius parameter in the [entry state](NormANN/Spec.lean#L108-L116). The real number $\varepsilon$ appears in the specification. The machine receives its integer parameter $k$.

## Inputs and assumptions

### Shape and word width

[`NormANN.Shape` · Spec.lean L32–42](NormANN/Spec.lean#L32-L42)

```lean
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
```

| Field | Meaning | Restriction |
|---|---|---|
| $n$ | Number of indexed data points | $n\ge1$ |
| $d$ | Dimension | $d\ge1$ |
| $k$ | Integer controlling the exponent and approximation | $k\ge2$ in the structure, $k=\lceil2/\varepsilon\rceil$ in [`Target`](NormANN/Spec.lean#L162-L170) |
| $B$ | Shared coordinate precision and range parameter | $B\ge1$ |
| $w$ | Width in bits of a word and an address | $B\le w$, with the additional lower bound in [`Target`](NormANN/Spec.lean#L162-L170) |

The definition permits $B=w$. The public theorem has no upper bound on $w$. The word width must accommodate addressing as well as the local computation. The precision of the oracle has a separate bound independent of $n,B,w$ once $d,k$ are fixed.

### Norm in supplied coordinates

[`NormANN.Vec` · Spec.lean L9](NormANN/Spec.lean#L9) · [`NormANN.John` · Spec.lean L11–17](NormANN/Spec.lean#L11-L17) · [Function coercion · Spec.lean L19](NormANN/Spec.lean#L19)

```lean
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

structure John (d : ℕ) where
  val : Vec d → ℝ
  upper : ∀ x, val x ≤ ‖x‖
  lower : ∀ x, ‖x‖ ≤ Real.sqrt d * val x
  nonneg : ∀ x, 0 ≤ val x
  add : ∀ x y, val (x+y) ≤ val x + val y
  smul : ∀ (a : ℝ) x, val (a • x) = |a| * val x

instance : CoeFun (John d) (fun _ => Vec d → ℝ) := ⟨John.val⟩
```

On $\mathbb R^d$ write $|x|_2$ for Euclidean length and $N(x)$ for the field `John.val`. The exact requirements are

$$
0\le N(x),\qquad N(x)\le |x|_2,\qquad |x|_2\le\sqrt d\,N(x),
$$

$$
N(x+y)\le N(x)+N(y),\qquad N(\lambda x)=|\lambda|N(x)
\quad(x,y\in\mathbb R^d,\ \lambda\in\mathbb R).
$$

These inequalities specify precisely the geometric information used from John's position. There is no requirement to exhibit a maximal-volume ellipsoid, compute a change of basis or supply the norm as a finite data structure. The [program interface](NormANN/Spec.lean#L49-L64) gives the machine access to the integer oracle. $N$ is the reference function in the correctness statement.

### Points and distances

[`NormANN.Tuple` · Spec.lean L21](NormANN/Spec.lean#L21) · [`NormANN.vec` · Spec.lean L22](NormANN/Spec.lean#L22) · [`NormANN.decode` · Spec.lean L23](NormANN/Spec.lean#L23) · [`NormANN.InBox` · Spec.lean L24](NormANN/Spec.lean#L24) · [`NormANN.Shape.close` · Spec.lean L130–131](NormANN/Spec.lean#L130-L131)

```lean
abbrev Tuple (d : ℕ) := Fin d → ℤ

noncomputable def vec (z : Tuple d) : Vec d := WithLp.toLp 2 (fun i => (z i : ℝ))

noncomputable def decode (B : ℕ) (z : Tuple d) : Vec d := (2^B : ℝ)⁻¹ • vec z

def InBox (b : ℕ) (z : Tuple d) := ∀ i, |z i| ≤ 2^b

noncomputable def close (N : John s.d) (P : Fin s.n → Tuple s.d) (q : Tuple s.d)
    (i : Fin s.n) (r : ℝ) := N (decode s.B q - decode s.B (P i)) ≤ r
```

`Fin m` indexes $0,\ldots,m-1$. A tuple $z$ is a function from `Fin d` to $\mathbb Z$. The map `vec` casts entries to reals. The represented point is
$$
D_B(z)=2^{-B}\operatorname{vec}(z).
$$

The predicate `InBox h z` means $|z_j|\le 2^h$ for all coordinates, including the endpoints. Both [data](NormANN/Spec.lean#L168-L170) and [queries](NormANN/Spec.lean#L140-L148) use $h=2B$. Each decoded entry is therefore on the $2^{-B}$ grid in $[-2^B,2^B]$. The input is a function $P:\{0,\ldots,n-1\}\to\mathbb Z^d$. It may repeat points. No separation, distinctness or distribution assumption is made.

Write $\operatorname{close}(q,i,r)$ for $N(D_B(q)-D_B(P_i))\le r$. The subtraction is on decoded real vectors. The comparison is inclusive for both the promise and the returned answer.

### Oracle contract

[`NormANN.Accurate` · Spec.lean L26–27](NormANN/Spec.lean#L26-L27)

```lean
def Accurate (N : John d) (b : ℕ) (oracle : Tuple d → ℤ) : Prop :=
  ∀ t, InBox b t → |(oracle t : ℝ) - N (vec t)| ≤ 1
```

For a single fixed function $a:\mathbb Z^d\to\mathbb Z$, require
$$
\forall t\in\mathbb Z^d,\quad
\max_j |t_j|\le 2^b \ \Longrightarrow\
|a(t)-N(\operatorname{vec}(t))|\le 1.
$$
After rescaling, the argument is $v=2^{-b}\operatorname{vec}(t)$ and the interpreted reply is $2^{-b}a(t)$, with error at most $2^{-b}$ on the grid in $[-1,1]^d$.

The same function is used for every call in both phases. Its values may round in either direction and may even give $-1$ at zero. Accuracy is required on the whole box, with no condition outside it. There is no distributional assumption, requirement of exactness, consistency across precisions or access to derivatives. Every actual request must also meet [`PortOK`](NormANN/Spec.lean#L78-L80), including signed representability. That is an obligation on the executions.

The following existence statement concerns a mathematical function. Implementing the oracle and accounting for its internal resources are separate from the RAM model.

[`NormANN.oracle_exists` · Examples.lean L40](NormANN/Examples.lean#L40)

```lean
theorem oracle_exists (N : John d) (b : ℕ) : ∃ a, Accurate N b a
```

### Approximation scale

[`NormANN.levels` · Spec.lean L29](NormANN/Spec.lean#L29) · [`NormANN.radius` · Spec.lean L30](NormANN/Spec.lean#L30)

```lean
def levels (d : ℕ) := Nat.clog 4 (4*d) + 1

def radius (d k : ℕ) := 2^46 * levels d * k^2
```

Let $L=1+\lceil\log_4(4d)\rceil$ and $R=2^{46}Lk^2$. The [soundness threshold](NormANN/Spec.lean#L145-L146) is **$5R$**. The [completeness promise](NormANN/Spec.lean#L147-L148) uses **$1$**. The logarithm in the asymptotic approximation inequality in [`Shape.Bounds`](NormANN/Spec.lean#L150-L158) is the natural logarithm.

## What Build and Query must do

[`NormANN.Shape.Implements` · Spec.lean L133–148](NormANN/Spec.lean#L133-L148)

```lean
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
```

Write $\mathcal B_B,\mathcal B_Q$ for the two limits, $K$ for the number of retained words and $a$ for the oracle. [`Shape.Fits`](NormANN/Spec.lean#L123-L128) must hold. The rest of the predicate has the following scope.

| Order | Quantifier and required condition | Source |
|---|---|---|
| 1 | For **every** initial ordinary memory $M_0$ containing $P_i$ at base $4di$ for all $i$, with arbitrary other contents | [Initial data](NormANN/Spec.lean#L135-L136) |
| 2 | Choose **a single** function $A(\rho,q)$ returning failure or a member of `Fin n` | [Answer function](NormANN/Spec.lean#L137) |
| 3 | For **every** build image $\rho$ there **exists** a terminal machine state $I$ of Build, starting from $M_0$ with protected length zero. It must meet $\mathcal B_B$ and return $K$ in register 0 | [Build](NormANN/Spec.lean#L138-L139) |
| 4 | For **every** legal $q$ and **every** memory $M$ agreeing with $I$ at addresses $0,\ldots,K-1$ and containing $q$ at base $K$ | [Query input](NormANN/Spec.lean#L140-L142) |
| 5 | For **every** second random image $\rho'$ there **exists** a terminal state of Query, starting afresh with $M$ and protected length $K$. It must meet $\mathcal B_Q$ and return the encoding of $A(\rho,q)$ | [Query](NormANN/Spec.lean#L142-L144) |

$A$ may depend on everything fixed through $M_0$. It has no arguments for the later scratch contents or $\rho'$. It is a specification function. The machine receives no advice from $A$. The same $I$ must support every legal query. The only memory required to survive is the first $K$ words. Query begins with fresh registers, and the caller supplies the query coordinates. The [register convention](NormANN/Spec.lean#L108-L116) and the [memory permissions](NormANN/Spec.lean#L72-L76) specify what can be reused or modified.

| Logical answer | Required value of register 0 | Meaning |
|---|---|---|
| `none` | $0$ | Failure |
| `some i` | $i+1$ | The original data ID $i$, numbered from zero internally |

The [result expression](NormANN/Spec.lean#L143-L144) converts this integer to a word. The [fit requirement](NormANN/Spec.lean#L123-L128) includes $n<2^w$, so the codes range from zero through $n$.

### Soundness on every legal query

[Exact clause](NormANN/Spec.lean#L145-L146)

$$
\forall \rho,\ \forall q\text{ in the input box},\ \forall i,\quad
A(\rho,q)=\operatorname{some}(i)
\ \Longrightarrow\ \operatorname{close}(q,i,5R).
$$

There is no near-neighbor promise in this implication. A query without a distance-one witness must still terminate within budget. It may fail or return any point within $5R$.

### Completeness for each fixed query

[Exact clause](NormANN/Spec.lean#L147-L148)

$$
\forall q\text{ in the input box},\quad
\big(\exists i,\ \operatorname{close}(q,i,1)\big)
\ \Longrightarrow\
\Pr_{\rho}\!\left[A(\rho,q)\ne\operatorname{none}\right]\ge \frac{99}{100}.
$$

The probability is over preprocessing only. The query is fixed outside that probability. Different queries can have different sets of successful build images. There is no simultaneous $99/100$ guarantee for all queries or for a query selected after inspecting the index. Termination, the resource limits and soundness hold for every image.

## Probability space

[`WordRam.wordEquivFin` · Random.lean L16–20](vendor/WordRam/Random.lean#L16-L20) · [`WordRam.wordFintype` · Random.lean L22–23](vendor/WordRam/Random.lean#L22-L23)

```lean
def wordEquivFin (w : Nat) : Word w ≃ Fin (modulus w) where
  toFun := BitVec.toFin
  invFun := BitVec.ofFin
  left_inv _ := ‹proof›
  right_inv _ := ‹proof›

instance wordFintype (w : Nat) : Fintype (Word w) :=
  Fintype.ofEquiv (Fin (modulus w)) (wordEquivFin w).symm
```

[`FiniteProbability.mean` · Finite.lean L16](vendor/Probability/Finite.lean#L16) · [`FiniteProbability.probability` · Finite.lean L18](vendor/Probability/Finite.lean#L18)

```lean
def mean (f : α → ℝ) : ℝ := (∑ a, f a) / Fintype.card α

def probability (event : α → Prop) : ℝ := mean (fun a => if event a then 1 else 0)
```

Here $\alpha$ is any finite type with the [finite-type instance parameter](vendor/Probability/Finite.lean#L11-L18). The word enumeration uses the bijection with `Fin (2^w)`. The [two inverse identities](vendor/WordRam/Random.lean#L16-L20) state that composing the two conversions in either order gives the identity.

Set $U=2^w$. A [`WordRam.RandomMemory`](vendor/WordRam/Memory.lean#L6) is a complete function from $U$ addresses to $U$ possible word values. The [event in the theorem](NormANN/Spec.lean#L147-L148) is evaluated by averaging its indicator over the $U^U$ such functions, each with weight $1/U^U$. Equivalently, different cells are independent uniform words and rereading the same address returns the same value. Only the permitted prefix can be inspected. The function space in the probability statement includes even cells never read by the program.

## Word-RAM and norm port

### Words, addresses and memory

[`WordRam.Word` · Word.lean L6](vendor/WordRam/Word.lean#L6) · [`WordRam.Addr` · Word.lean L7](vendor/WordRam/Word.lean#L7) · [`WordRam.modulus` · Word.lean L8](vendor/WordRam/Word.lean#L8) · [`WordRam.word` · Word.lean L10](vendor/WordRam/Word.lean#L10)

```lean
abbrev Word (w : Nat) := BitVec w

abbrev Addr (w : Nat) := Word w

abbrev modulus (w : Nat) := 2 ^ w

def word (w n : Nat) : Word w := BitVec.ofNat w n
```

[`WordRam.unsignedMod` · Word.lean L14](vendor/WordRam/Word.lean#L14) · [`WordRam.unsignedShiftRight` · Word.lean L18–19](vendor/WordRam/Word.lean#L18-L19)

```lean
def unsignedMod (x y : Word w) : Word w := word w (x.toNat % y.toNat)

def unsignedShiftRight (x count : Word w) : Word w :=
  word w (x.toNat >>> count.toNat)
```

A word is a $w$-bit vector. Its unsigned representative belongs to $[0,2^w)$ and `word w n` takes $n$ modulo $2^w$. The signed interpretation used at the oracle port is two's complement, with range $[-2^{w-1},2^{w-1}-1]$ for the allowed positive widths. The [arithmetic operations](vendor/WordRam/Word.lean#L46-L58) use modular word addition, subtraction and multiplication. Unsigned remainder uses natural-number remainder, [including divisor zero](vendor/WordRam/Word.lean#L60-L62) with $x\bmod 0=x$. Right shift is logical with the full unsigned count. [A shift by at least $w$](vendor/WordRam/Word.lean#L31-L32) yields zero.

[`WordRam.DataMemory` · Memory.lean L5](vendor/WordRam/Memory.lean#L5) · [`WordRam.RandomMemory` · Memory.lean L6](vendor/WordRam/Memory.lean#L6) · [`WordRam.update` · Memory.lean L8–9](vendor/WordRam/Memory.lean#L8-L9)

```lean
abbrev DataMemory (w : Nat) := Addr w → Word w

abbrev RandomMemory (w : Nat) := Addr w → Word w

def update [DecidableEq α] (f : α → β) (a : α) (v : β) : α → β :=
  fun b => if b = a then v else f b
```

The two memories have the same type. Ordinary memory is part of the mutable state. Random memory is an independent, immutable argument to the transition function. Both are total functions. The [access rules](NormANN/Spec.lean#L72-L80) impose finite address bounds on runs. An update replaces a single value and leaves every other entry unchanged.

### Operands, instructions and programs

[`WordRam.Reg` · Program.lean L5](vendor/WordRam/Program.lean#L5) · [`WordRam.Registers` · Program.lean L6](vendor/WordRam/Program.lean#L6) · [`WordRam.Operand` · Program.lean L8–11](vendor/WordRam/Program.lean#L8-L11) · [`WordRam.Operand.eval` · Program.lean L13–15](vendor/WordRam/Program.lean#L13-L15)

```lean
abbrev Reg (R : Nat) := Fin R

abbrev Registers (w R : Nat) := Reg R → Word w

inductive Operand (R : Nat) where
  | reg (r : Reg R)
  | imm (n : Nat)
  deriving DecidableEq, Repr

def Operand.eval (rs : Registers w R) : Operand R → Word w
  | .reg r => rs r
  | .imm n => word w n
```

[`WordRam.Comparison` · Program.lean L17–19](vendor/WordRam/Program.lean#L17-L19) · [`WordRam.Comparison.test` · Program.lean L21–26](vendor/WordRam/Program.lean#L21-L26)

```lean
inductive Comparison where
  | eq | ne | lt | le
  deriving DecidableEq, Repr

def Comparison.test (c : Comparison) (x y : Word w) : Bool :=
  match c with
  | .eq => x == y
  | .ne => x != y
  | .lt => x.toNat < y.toNat
  | .le => x.toNat ≤ y.toNat
```

[`WordRam.Instr` · Program.lean L28–43](vendor/WordRam/Program.lean#L28-L43) · [`WordRam.Program` · Program.lean L45](vendor/WordRam/Program.lean#L45)

```lean
inductive Instr (R : Nat) where
  | mov (dst : Reg R) (src : Operand R)
  | add (dst : Reg R) (x y : Operand R)
  | sub (dst : Reg R) (x y : Operand R)
  | mul (dst : Reg R) (x y : Operand R)
  | mod (dst : Reg R) (x y : Operand R)
  | shr (dst : Reg R) (x count : Operand R)
  | load (dst : Reg R) (addr : Operand R)
  | store (addr src : Operand R)
  | rload (dst : Reg R) (addr : Operand R)
  | branch (cmp : Comparison) (x y : Operand R) (target : Nat)
  | jump (target : Nat)
  | call (link : Reg R) (target : Nat)
  | jumpReg (target : Operand R)
  | halt
  deriving DecidableEq, Repr

abbrev Program (R : Nat) := Array (Instr R)
```

[`NormANN.Program` · Spec.lean L49–51](NormANN/Spec.lean#L49-L51) · [`NormANN.Machine` · Spec.lean L53](NormANN/Spec.lean#L53)

```lean
structure Program where
  code : WordRam.Program 16
  ports : List ℕ

abbrev Machine (w : ℕ) := State w 16
```

`WordRam.Program R` is an instruction array with $R$ registers. `NormANN.Program` fixes $R=16$ and carries a list of program-counter positions for the norm port. Both the array and the list are fixed across all inputs. Register indices range from 0 through 15. Immediates are fixed natural numbers converted to $w$-bit words. Equality is word equality. Order comparisons are unsigned.

### State and ordinary transitions

[`WordRam.State` · Machine.lean L6–9](vendor/WordRam/Machine.lean#L6-L9) · [`WordRam.State.initial` · Machine.lean L11–12](vendor/WordRam/Machine.lean#L11-L12) · [`WordRam.State.put` · Machine.lean L16–17](vendor/WordRam/Machine.lean#L16-L17)

```lean
structure State (w R : Nat) where
  pc : Nat
  regs : Registers w R
  mem : DataMemory w

def State.initial (regs : Registers w R) (mem : DataMemory w) : State w R :=
  ⟨0, regs, mem⟩

def State.put (s : State w R) (dst : Reg R) (v : Word w) : State w R :=
  { s with pc := s.pc + 1, regs := update s.regs dst v }
```

[`WordRam.Access` · Machine.lean L19–23](vendor/WordRam/Machine.lean#L19-L23) · [`WordRam.Fault` · Machine.lean L37–39](vendor/WordRam/Machine.lean#L37-L39) · [`WordRam.StepResult` · Machine.lean L41–44](vendor/WordRam/Machine.lean#L41-L44)

```lean
inductive Access (w : Nat) where
  | dataRead (address : Addr w) (value : Word w)
  | dataWrite (address : Addr w) (value : Word w)
  | randomRead (address : Addr w) (value : Word w)
  deriving DecidableEq, Repr

inductive Fault where
  | invalidPC (pc : Nat)
  deriving DecidableEq, Repr

inductive StepResult (w R : Nat) where
  | next (state : State w R) (access : Option (Access w))
  | halt
  | fault (reason : Fault)
```

The program counter is a natural number in the transition semantics. It starts at zero. The following table summarizes the cases of [`WordRam.step`](vendor/WordRam/Machine.lean#L52-L73). All operands use the incoming register values. A normal fall-through advances the counter by one.

| Instruction | Effect and next program counter | Source |
|---|---|---|
| Missing instruction | Fault at the current counter | [Fetch](vendor/WordRam/Machine.lean#L52-L55) |
| `mov`, `add`, `sub`, `mul`, `mod`, `shr` | Write the selected result to the destination and fall through | [Arithmetic](vendor/WordRam/Machine.lean#L56-L61) |
| `load` | Read ordinary memory into the destination, emit a data-read event and fall through | [Load](vendor/WordRam/Machine.lean#L62) |
| `store` | Update ordinary memory, emit a data-write event and fall through | [Store](vendor/WordRam/Machine.lean#L63-L65) |
| `rload` | Read the random image into the destination, emit a random-read event and fall through | [Random read](vendor/WordRam/Machine.lean#L66) |
| `branch` | Jump to an absolute target if the comparison holds, otherwise fall through | [Branch](vendor/WordRam/Machine.lean#L67-L68) |
| `jump` | Set the counter to a fixed absolute target | [Jump](vendor/WordRam/Machine.lean#L69) |
| `call` | Store the next counter as a word in the link register and jump to the target | [Call](vendor/WordRam/Machine.lean#L70-L71) |
| `jumpReg` | Set the counter to the unsigned value of the operand | [Indirect jump](vendor/WordRam/Machine.lean#L72) |
| `halt` | Stop unless the norm-port rule below applies | [Halt](vendor/WordRam/Machine.lean#L73) |

[`WordRam.step` · Machine.lean L52–73](vendor/WordRam/Machine.lean#L52-L73)

```lean
def step (p : Program R) (rho : RandomMemory w) (s : State w R) : StepResult w R :=
  let val := Operand.eval s.regs
  match p[s.pc]? with
  | none => .fault (.invalidPC s.pc)
  | some (.mov d x) => .next (s.put d (val x)) none
  | some (.add d x y) => .next (s.put d (val x + val y)) none
  | some (.sub d x y) => .next (s.put d (val x - val y)) none
  | some (.mul d x y) => .next (s.put d (val x * val y)) none
  | some (.mod d x y) => .next (s.put d (unsignedMod (val x) (val y))) none
  | some (.shr d x count) => .next (s.put d (unsignedShiftRight (val x) (val count))) none
  | some (.load d a) => .next (s.put d (s.mem (val a))) (some (.dataRead (val a) (s.mem (val a))))
  | some (.store a x) =>
      .next { s with pc := s.pc + 1, mem := update s.mem (val a) (val x) }
        (some (.dataWrite (val a) (val x)))
  | some (.rload d a) => .next (s.put d (rho (val a))) (some (.randomRead (val a) (rho (val a))))
  | some (.branch cmp x y target) =>
      .next { s with pc := if cmp.test (val x) (val y) then target else s.pc + 1 } none
  | some (.jump target) => .next { s with pc := target } none
  | some (.call link target) =>
      .next { s with pc := target, regs := update s.regs link (word w (s.pc + 1)) } none
  | some (.jumpReg target) => .next { s with pc := (val target).toNat } none
  | some .halt => .halt
```

The access event records an address and the value read or written. Non-memory instructions emit no access event. The instruction array and the natural-number counter are separate from ordinary data memory. [`Shape.Fits`](NormANN/Spec.lean#L123-L128) constrains the lengths of both code arrays. The charged model counts transitions, with no additional accounting for the Lean interpreter's own work.

### One oracle request

[`NormANN.buffer` · Spec.lean L55–56](NormANN/Spec.lean#L55-L56) · [`NormANN.isPort` · Spec.lean L58–59](NormANN/Spec.lean#L58-L59) · [`NormANN.tick` · Spec.lean L61–64](NormANN/Spec.lean#L61-L64)

```lean
def buffer (s : Machine w) (d : ℕ) : Tuple d :=
  fun i => (s.mem (s.regs 0 + word w i.val)).toInt

def isPort (p : Program) (pc : ℕ) : Bool :=
  p.ports.contains pc && (p.code[pc]? == some .halt)

def tick (p : Program) (oracle : Tuple d → ℤ) (ρ : RandomMemory w)
    (s : Machine w) : StepResult w 16 :=
  if isPort p s.pc then .next (s.put 0 (BitVec.ofInt w (oracle (buffer s d)))) none
  else step p.code ρ s
```

[`NormANN.PortOK` · Spec.lean L78–80](NormANN/Spec.lean#L78-L80)

```lean
def PortOK (b : ℕ) (oracle : Tuple d → ℤ) (s : Machine w) (words : ℕ) : Prop :=
  (s.regs 0).toNat + d ≤ words ∧ InBox b (buffer s d) ∧
  (BitVec.ofInt w (oracle (buffer s d))).toInt = oracle (buffer s d)
```

The norm extension applies at a counter in `ports` **and** with a fetched `halt` instruction. At such a position, write $p$ for the unsigned incoming value of register 0.

1. Read $d$ consecutive ordinary words starting at $p$, each as a signed integer. This forms $t=$ `buffer s d`.
2. Obtain $a(t)$, write its $w$-bit signed encoding into register 0 and advance the counter. Other registers and ordinary memory are unchanged.
3. The [execution rule](NormANN/Spec.lean#L83-L91) requires $p+d\le\ell.\mathrm{words}$, `InBox b t` and exact signed round-trip of the reply. Each call counts as one step and one oracle request. The buffer read emits no ordinary access event. Its bounds are checked by `PortOK`.

The instructions that populate and use the buffer are charged individually. There is no separate charge for each of the $d$ reads internal to the port. The size of an oracle implementation and its internal time, storage and representation are outside these limits. The [ordinary `call` instruction](vendor/WordRam/Machine.lean#L70-L71) has control-flow semantics and is distinct from this request.

## Encoding and entry state

### Coordinates in ordinary memory

[`NormANN.encoded` · Spec.lean L98–100](NormANN/Spec.lean#L98-L100) · [`NormANN.containsPoint` · Spec.lean L102–103](NormANN/Spec.lean#L102-L103)

```lean
def encoded (w : ℕ) (z : ℤ) (i : Fin 4) : Word w :=
  if i.val = 0 then word w (if z < 0 then 1 else 0)
  else word w (z.natAbs / 2^(w*(i.val-1)))

def containsPoint (mem : DataMemory w) (base : ℕ) (z : Tuple d) :=
  ∀ (i : Fin d) (j : Fin 4), mem (word w (base + 4*i.val+j.val)) = encoded w (z i) j
```

The input convention for an integer coordinate $z$ uses four consecutive words. With $U=2^w$, these are

| Offset | Unsigned word value |
|---|---|
| 0 | $1$ if $z<0$, otherwise $0$ |
| 1 | $\lvert z\rvert\bmod U$ |
| 2 | $\lfloor \lvert z\rvert/U\rfloor\bmod U$ |
| 3 | $\lfloor \lvert z\rvert/U^2\rfloor\bmod U$ |

The third magnitude word covers the endpoints $|z|=2^{2w}$ when $B=w$. A tuple at base $p$ uses offsets $4j+r$ for $0\le j<d$, $0\le r<4$. The address expression is converted to a word. [The layout requirements](NormANN/Spec.lean#L123-L128) cover both full input regions. The [oracle buffer](NormANN/Spec.lean#L55-L56) uses one signed word per coordinate instead of this external four-word format.

### Starting registers

[`NormANN.Shape.start` · Spec.lean L108–116](NormANN/Spec.lean#L108-L116)

```lean
def start (kept : ℕ) (mem : DataMemory s.w) : Machine s.w :=
  .initial (fun i => word s.w (match i.val with
    | 0 => s.n
    | 1 => s.d
    | 2 => s.k
    | 3 => s.B
    | 4 => s.w
    | 5 => kept
    | _ => 0)) mem
```

Both phases start at counter zero. The supplied ordinary memory is passed unchanged into the initial state. Every entry in the table is converted with [`WordRam.word`](vendor/WordRam/Word.lean#L10).

| Register | Build | Query |
|---|---|---|
| 0 | $n$ | $n$ |
| 1 | $d$ | $d$ |
| 2 | $k$ | $k$ |
| 3 | $B$ | $B$ |
| 4 | $w$ | $w$ |
| 5 | $0$ | $K$ |
| 6 through 15 | $0$ | $0$ |

Build starts with [data at addresses $0,\ldots,4dn-1$](NormANN/Spec.lean#L135-L139). Query starts with [the retained prefix followed immediately by the query](NormANN/Spec.lean#L140-L144), occupying $[0,K)$ and $[K,K+4d)$ respectively. Preparing the caller's initial data and placing the new query are preconditions. The `Runs` counters start at the entry states. The specification does not require the retained index to preserve the original data layout. It requires that the resulting prefix support the stipulated queries.

## Execution and charges

### Limits and legal accesses

[`NormANN.Limits` · Spec.lean L66–70](NormANN/Spec.lean#L66-L70) · [`NormANN.Shape.Budget` · Spec.lean L118–121](NormANN/Spec.lean#L118-L121)

```lean
structure Limits where
  words : ℕ
  random : ℕ
  steps : ℕ
  calls : ℕ

structure Budget where
  build : Limits
  kept : ℕ
  query : Limits
```

A limit record $\ell$ consists of four natural numbers. `words` and `random` are exclusive upper address bounds, measured from zero. They restrict the range, even for sparse accesses. `steps` and `calls` bound the total instructions and norm requests in one invocation. A budget is a build record, a retained length $K$ and a query record.

[`NormANN.Permitted` · Spec.lean L72–76](NormANN/Spec.lean#L72-L76)

```lean
def Permitted (l : Limits) (protectedWords : ℕ) : Option (Access w) → Prop
  | none => True
  | some (.dataRead a _) => a.toNat < l.words
  | some (.dataWrite a _) => protectedWords ≤ a.toNat ∧ a.toNat < l.words
  | some (.randomRead a _) => a.toNat < l.random
```

For protected length $r$, ordinary reads may use $[0,\ell.\mathrm{words})$, ordinary writes may use $[r,\ell.\mathrm{words})$, and random reads may use $[0,\ell.\mathrm{random})$. The test uses the final unsigned address. The [two runs](NormANN/Spec.lean#L138-L144) set $r=0$ for Build and $r=K$ for Query. Permission for an absent event always holds. Norm calls have an additional check.

### Exact execution and bounded execution

[`NormANN.Exec` · Spec.lean L83–91](NormANN/Spec.lean#L83-L91) · [`NormANN.Runs` · Spec.lean L93–95](NormANN/Spec.lean#L93-L95)

```lean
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
```

`Exec p a ρ b r ℓ s t m c` is an inductive relation. Here $s,t$ are machine states, $m$ is the **exact** number of steps, and $c$ is the **exact** number of norm requests.

* A terminal halt costs one step and zero calls. It leaves the state unchanged.
* A next transition must agree with [`tick`](NormANN/Spec.lean#L61-L64) and satisfy [`Permitted`](NormANN/Spec.lean#L72-L76). A port transition must additionally satisfy [`PortOK`](NormANN/Spec.lean#L78-L80). The suffix must be an execution with the same program, oracle, image, precision, protected length and limit record. The step adds one instruction and adds one call exactly at a port.
* There is no accepting constructor for a faulty fetch or an infinite execution. `Runs` requires a finite execution with $m\le\ell.\mathrm{steps}$ and $c\le\ell.\mathrm{calls}$.

The following related statements specify what the existential terminal states mean. They are consequences recorded separately in the repository. In the first three signatures the surrounding [section variables](NormANN/Machine.lean#L5-L6) fix the program, oracle, random image, limits, precision, protected length, states and counters.

[`NormANN.Exec.unique` · Machine.lean L9–10](NormANN/Machine.lean#L9-L10) · [`NormANN.Exec.frame` · Machine.lean L22–23](NormANN/Machine.lean#L22-L23) · [`NormANN.Exec.no_random` · Machine.lean L42–43](NormANN/Machine.lean#L42-L43) · [`NormANN.Exec.charges` · Launch.lean L6–7](NormANN/Launch.lean#L6-L7)

```lean
theorem Exec.unique (h : Exec p oracle ρ b r l s t m c)
    (g : Exec p oracle ρ b r l s u m' c') : t = u ∧ m = m' ∧ c = c'

theorem Exec.frame (h : Exec p oracle ρ b r l s t m c) (a : Addr w)
    (outside : a.toNat < r ∨ l.words ≤ a.toNat) : t.mem a = s.mem a

theorem Exec.no_random (h : Exec p oracle ρ b r l s t m c)
    (z : l.random = 0) (ρ' : RandomMemory w) : Exec p oracle ρ' b r l s t m c

theorem Exec.charges {s t : Machine w} {a : Tuple d → ℤ} {ρ : RandomMemory w}
    (h : Exec p a ρ b r l s t m c) : c ≤ m
```

For a fixed start and fixed parameters, terminal state and exact charges are unique. An address outside the permitted write interval keeps its initial value. A zero random limit permits replacement of the whole image with the same execution and charges. The number of oracle requests is at most the number of steps.

### Capacity and addressability

[`NormANN.Shape.Fits` · Spec.lean L123–128](NormANN/Spec.lean#L123-L128)

```lean
def Fits (bd : Budget) (bp qp : Program) : Prop :=
  let u := 2^s.w
  bp.code.size < u ∧ qp.code.size < u ∧ s.n < u ∧ s.d < u ∧ s.k < u ∧
  4*s.d*s.n ≤ bd.build.words ∧ bd.kept ≤ bd.build.words ∧ bd.build.words < u ∧
  bd.build.random ≤ u ∧ bd.kept + 4*s.d ≤ bd.query.words ∧ bd.query.words < u ∧
  bd.query.random = 0
```

With $U=2^w$, the full list of conditions is

* Both code sizes and each of $n,d,k$ are strictly less than $U$.
* $4dn\le\mathcal B_B.\mathrm{words}$, $K\le\mathcal B_B.\mathrm{words}<U$, and $\mathcal B_B.\mathrm{random}\le U$.
* $K+4d\le\mathcal B_Q.\mathrm{words}<U$ and $\mathcal B_Q.\mathrm{random}=0$.

These are conclusions required in [`Shape.Implements`](NormANN/Spec.lean#L133-L148). They do not posit that the inputs already come with a successful execution. There is no one-word requirement on the mathematical charge counters. The retained length counts a prefix of ordinary memory rather than any registers carried between calls.

## Public resource bounds

[`NormANN.Shape.Bounds` · Spec.lean L150–158](NormANN/Spec.lean#L150-L158)

```lean
def Bounds (bd : Budget) (ε : ℝ) (C : ℕ) : Prop :=
  let poly := ((2*s.d:ℝ)*s.k)^C
  let build := (s.n:ℝ)^(1+ε)*poly
  let query := (s.n:ℝ)^ε*poly
  (bd.build.steps:ℝ) ≤ build ∧ (bd.build.words:ℝ) ≤ build ∧
  (bd.build.random:ℝ) ≤ build ∧ bd.build.calls ≤ bd.build.steps ∧
  (bd.query.steps:ℝ) ≤ query ∧ bd.query.calls ≤ bd.query.steps ∧
  (bd.query.words:ℝ) ≤ bd.kept + poly ∧
  5*(radius s.d s.k:ℝ) ≤ C * ε⁻¹^2 * Real.log (2*s.d)
```

Let $P_C=(2dk)^C$, $T_B=n^{1+\varepsilon}P_C$, $T_Q=n^\varepsilon P_C$. All numeric comparisons to the real-valued budgets use the natural counts embedded in the reals.

| Quantity | Exact required bound | Source |
|---|---|---|
| Build steps and peak ordinary words | Each at most $T_B$ | [Build](NormANN/Spec.lean#L151-L154) |
| Build random range and calls | Random range at most $T_B$ and call limit at most the step limit | [Randomness and calls](NormANN/Spec.lean#L155) |
| Query steps and calls | Steps at most $T_Q$ and call limit at most the step limit | [Query](NormANN/Spec.lean#L156) |
| Query ordinary words, including retained index and query input | At most $K+P_C$ | [Space](NormANN/Spec.lean#L157) |
| Approximation | $5R\le C\varepsilon^{-2}\ln(2d)$ | [Approximation](NormANN/Spec.lean#L158) |

The [capacity conditions](NormANN/Spec.lean#L123-L128) additionally bound $K$ by the Build word limit and disallow random reads by Query. The [build quantifier](NormANN/Spec.lean#L138-L139) requires these budgets for **every** random image. Build time is a worst-case guarantee. `Bounds` counts word-RAM instructions, including calls, and words of addressable storage. The [bit-space statement](#counting-bits) introduces an upper condition on width when converting word counts to bits.

## Concrete choices

[`Target`](NormANN/Spec.lean#L162-L170) quantifies over a program pair and two functions. The [witnesses supplied for `verified`](NormANN/Finish.lean#L32-L35) are [`Asm.buildProgram`](NormANN/BuildCode.lean#L8), [`Asm.queryProgram`](NormANN/QueryCode.lean#L9), [`oracleBits`](NormANN/Reduction.lean#L9), [`Shape.budget`](NormANN/Arena.lean#L28-L30) and
$$
C_{\rm target}=2^{55}+m_B+m_Q,
$$
where $m_B,m_Q$ are the sizes of the two instruction arrays. The [assembly audit](Audit.lean#L26-L35) checks $m_B=7{,}441{,}672$ and $m_Q=4{,}913{,}880$. They are **static program lengths**. Neither is a bound on the number of executed instructions.

[All definitions of the generated programs](program-definitions.md) are given separately. Their entry points are [`Asm.buildBody`](NormANN/BuildCode.lean#L7) and [`Asm.queryBody`](NormANN/QueryCode.lean#L8) wrapped by [`Asm.program`](NormANN/Launch.lean#L78-L79), which includes startup and result delivery. The following concrete statements let a reader inspect the parameters and bounds without expanding the programs.

### Local precision and repetition counts

[`NormANN.digits` · Tuning.lean L6](NormANN/Tuning.lean#L6) · [`NormANN.base` · Tuning.lean L7](NormANN/Tuning.lean#L7) · [`NormANN.oracleBits` · Reduction.lean L9](NormANN/Reduction.lean#L9)

```lean
def digits (d k : ℕ) := 30+Nat.clog 2 (d*k)

def base (d k : ℕ) := 2^digits d k

def oracleBits (d k : ℕ) := 32*digits d k
```

Put $u=30+\lceil\log_2(dk)\rceil$ and $W=2^u$. The selected precision is $b=32u$. $W$ is a numerical scale. The physical word size is the separate quantity $w$.

[`NormANN.height` · Tree.lean L7](NormANN/Tree.lean#L7) · [`NormANN.repeatUnits` · Forest.lean L7](NormANN/Forest.lean#L7) · [`NormANN.copies` · Forest.lean L8](NormANN/Forest.lean#L8) · [`NormANN.trialCap` · CappedTrials.lean L74](CappedTrials.lean#L74)

```lean
def height (s : ℕ) := 4096 * Nat.clog 2 s + 1

def repeatUnits (n k : ℕ) := 2^((Nat.clog 2 n + k-1) / k)

def copies (n k : ℕ) := repeatUnits n k * 7

def trialCap (k : ℕ) := 4096 * (14 + (k.log2 + 1))
```

For $n,d,k$ in the theorem, the following symbols abbreviate the natural numbers in those definitions.

| Symbol | Formula | Use |
|---|---|---|
| $H$ | $4096\lceil\log_2 n\rceil+1$ | [Levels allocated per tree](NormANN/Tree.lean#L7) |
| $F$ | $7\cdot 2^{\lceil\lceil\log_2 n\rceil/k\rceil}$ | [Number of trees](NormANN/Forest.lean#L7-L8) |
| $J$ | $4096(14+\lfloor\log_2 k\rfloor+1)$ | [Trial cap per node](CappedTrials.lean#L74) |

The division in `repeatUnits` is natural-number division. The displayed ceiling formula uses positive $k$. At $n=1$ the choices are $H=1$ and $F=7$.

### Random and retained words

[`NormANN.sampleWords` · Random.lean L7–8](NormANN/Random.lean#L7-L8) · [`NormANN.randomWords` · Random.lean L9–10](NormANN/Random.lean#L9-L10)

```lean
def sampleWords (d k : ℕ) :=
  levels d * ((base d k)^14 * (20*digits d k * (d*1))) + levels d*d*1

def randomWords (n d k : ℕ) :=
  copies n k * (height n * (trialCap k * (1+sampleWords d k)))
```

With $L$ from [`levels`](NormANN/Spec.lean#L29), let $S=L W^{14}(20u)d+Ld$ denote the number of sample words. The total random address range for Build is
$$
D_{\mathrm{rand}}=FHJ(1+S).
$$
The leading word per draw is the [candidate selector](NormANN/DrawCode.lean#L7-L11). The subsequent sample includes the randomness for the numerical evaluator and its thresholds. The range reserves space even for draws that are never used. The [initial address](NormANN/TreeStart.lean#L48-L51) and the [child address](NormANN/ForkCode.lean#L7-L8) depend on the tree and depth. Children of the same parent receive the same next-depth address.

[`NormANN.stride` · Records.lean L5](NormANN/Records.lean#L5) · [`NormANN.treeWords` · Records.lean L6](NormANN/Records.lean#L6) · [`NormANN.root` · Records.lean L7](NormANN/Records.lean#L7) · [`NormANN.retained` · Records.lean L8](NormANN/Records.lean#L8)

```lean
def stride (d k : ℕ) := 3+sampleWords d k

def treeWords (n d k : ℕ) := stride d k*(4*n)

def root (n d k i : ℕ) := 4*d*n + treeWords n d k*i

def retained (n d k : ℕ) := root n d k (copies n k)
```

The node stride is $3+S$ words. Each tree reserves $4n(3+S)$ words. Tree $i$ begins at $4dn+4n(3+S)i$, and the retained length is
$$
K=4dn+4nF(3+S).
$$
This includes the data and spare record capacity. The [program appendix](program-definitions.md#building-the-forest) gives the exact record writes.

### Budget functions

[`NormANN.Shape.keep` · Arena.lean L11](NormANN/Arena.lean#L11) · [`NormANN.Shape.W` · Arena.lean L12](NormANN/Arena.lean#L12) · [`NormANN.Shape.scratch` · Arena.lean L13](NormANN/Arena.lean#L13) · [`NormANN.Shape.rounds` · Arena.lean L14](NormANN/Arena.lean#L14) · [`NormANN.Shape.work` · Arena.lean L15](NormANN/Arena.lean#L15)

```lean
def keep := retained s.n s.d s.k

def W := base s.d s.k

def scratch := s.W^32

def rounds := copies s.n s.k * height s.n

def work := s.rounds*s.W^128
```

[`NormANN.Shape.space` · Arena.lean L26](NormANN/Arena.lean#L26) · [`NormANN.Shape.budget` · Arena.lean L28–30](NormANN/Arena.lean#L28-L30)

```lean
def space (build : Bool) := s.keep+(if build then 18*s.n else 4*s.d)+s.d+s.scratch

def budget : Budget :=
  ⟨⟨s.space true,randomWords s.n s.d s.k,s.n*s.work,s.n*s.work⟩,
   s.keep,⟨s.space false,0,s.work,s.work⟩⟩
```

Write $T=FHW^{128}$. In the [order of fields in `Limits`](NormANN/Spec.lean#L66-L70) the concrete values are

| Phase | Ordinary words | Random words | Step limit | Call limit |
|---|---|---|---|---|
| [Build](NormANN/Arena.lean#L26-L29) | $K+18n+d+W^{32}$ | $D_{\rm rand}$ | $nT$ | $nT$ |
| [Query](NormANN/Arena.lean#L26-L30) | $K+5d+W^{32}$ | $0$ | $T$ | $T$ |

These are upper limits, with `kept` equal to $K$. The additional Query allowance includes the $4d$ input words. The top-level limits use the step ceilings as call ceilings. They do not assert that every step invokes the oracle. The random range counts words separately from the Build ordinary memory.

### Concrete machine statement

[`NormANN.Shape.widthBase` · Width.lean L5](NormANN/Width.lean#L5) · [`NormANN.Shape.bits` · Width.lean L6](NormANN/Width.lean#L6) · [`NormANN.Shape.Room` · Width.lean L39](NormANN/Width.lean#L39) · [`NormANN.Shape.Legal` · Reduction.lean L17](NormANN/Reduction.lean#L17)

```lean
def widthBase := 2*s.n*s.d*s.k

def bits := Nat.clog 2 s.widthBase

def Room := 16384*s.bits ≤ s.w

def Legal (P : Fin s.n → Tuple s.d) := ∀ i, InBox (2*s.B) (P i)
```

`bits` is $\lceil\log_2(2ndk)\rceil$. `Room` is the internal sufficient width condition $16384\,\mathrm{bits}\le w$. `Legal` abbreviates the pointwise coordinate restriction in [`Target`](NormANN/Spec.lean#L162-L170).

[`NormANN.Shape.machines` · Finish.lean L11–15](NormANN/Finish.lean#L11-L15)

```lean
theorem Shape.machines (s : Shape) (hw : s.Room)
    (pb : buildProgram.code.size ≤ s.w) (pq : queryProgram.code.size ≤ s.w)
    (N : John s.d) (a : Tuple s.d → ℤ) (ha : Accurate N (oracleBits s.d s.k) a)
    (P : Fin s.n → Tuple s.d) (hp : s.Legal P) :
    s.Implements buildProgram queryProgram (oracleBits s.d s.k) s.budget N a P
```

For every shape with `Room`, $m_B\le w$ and $m_Q\le w$, every allowed norm, every accurate oracle and every legal data set, the named programs meet [`Shape.Implements`](NormANN/Spec.lean#L133-L148) with the displayed precision and budget. The two code-size hypotheses here compare the instruction counts directly to **$w$**, a conservative sufficient condition. [`Shape.Fits`](NormANN/Spec.lean#L123-L128) separately requires that the lengths be less than $2^w$. The statement of `machines` itself needs no $\varepsilon$ parameter.

### Explicit growth statements

[`NormANN.Shape.work_bound` · Growth.lean L62–63](NormANN/Growth.lean#L62-L63) · [`NormANN.Shape.bounds` · Approximation.lean L47–48](NormANN/Approximation.lean#L47-L48)

```lean
theorem work_bound {ε : ℝ} (he : 0 < ε) (hk : s.k = ⌈2/ε⌉₊) :
    (s.work:ℝ) ≤ (s.n:ℝ)^ε * ((2*s.d:ℝ)*s.k)^4096

theorem bounds {ε : ℝ} (he : 0 < ε) (he' : ε < 1) (hk : s.k = ⌈2/ε⌉₊)
    {C : ℕ} (hc : 2^55 ≤ C) : s.Bounds s.budget ε C
```

In these declarations the [shape parameter for `work_bound`](NormANN/Growth.lean#L40-L41) and the [shape parameter for `bounds`](NormANN/Approximation.lean#L24-L25) are fixed. The first statement uses $0<\varepsilon$ and $k=\lceil 2/\varepsilon\rceil$. It gives the explicit bound
$$
T\le n^\varepsilon(2dk)^{4096}.
$$
The second adds $\varepsilon<1$ and applies to every natural $C\ge2^{55}$. It gives the full [`Shape.Bounds`](NormANN/Spec.lean#L150-L158) predicate. In particular, the public predicate uses one common exponent $C$ while the explicit work bound has exponent $4096$.

## Counting bits

[`NormANN.Shape.allWords` · BitSpace.lean L8](NormANN/BitSpace.lean#L8) · [`NormANN.Shape.bit_space` · BitSpace.lean L64–66](NormANN/BitSpace.lean#L64-L66)

```lean
def allWords := s.space true + s.space false + randomWords s.n s.d s.k + 16

theorem bit_space {ε : ℝ} (he : 0 < ε) (hk : s.k = ⌈2/ε⌉₊)
    {C : ℕ} (hw : s.w ≤ s.B+C*s.bits) :
    ((s.allWords*s.w:ℕ):ℝ) ≤ (s.B+C:ℝ)*((s.n:ℝ)^(1+ε)*((2*s.d:ℝ)*s.k)^4096)
```

`allWords` is a conservative sum of both ordinary memory limits, the complete **reserved** random prefix and 16 registers. It counts the retained region twice. With $A$ denoting this sum, [`Shape.bit_space`](NormANN/BitSpace.lean#L64-L66) states for any natural $C$ that
$$
0<\varepsilon,\quad k=\lceil 2/\varepsilon\rceil,\quad
w\le B+C\lceil\log_2(2ndk)\rceil
\quad\Longrightarrow\quad
Aw\le(B+C)n^{1+\varepsilon}(2dk)^{4096}.
$$

This is an **upper** condition on $w$, distinct from the lower bound in [`Target`](NormANN/Spec.lean#L162-L170). It is used to express a bit count in terms of $B,n,d,k$. The formula excludes the fixed program text and oracle implementation. It does not charge for storing an entire function on all $2^w$ random addresses. It counts the allowed address range. The time model throughout is charged word-RAM steps.

## The theorem at a chosen width

[`NormANN.Shape.standard` · BitSpace.lean L78–93](NormANN/BitSpace.lean#L78-L93)

```lean
noncomputable def standard {n d B : ℕ} (hn : 0 < n) (hd : 0 < d) (hB : 0 < B)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1) : Shape where
  n := n
  d := d
  k := ⌈2/ε⌉₊
  B := B
  w := max B (max buildProgram.code.size (max queryProgram.code.size
    (16384*Nat.clog 2 (2*n*d*⌈2/ε⌉₊))))
  hn := hn
  hd := hd
  hk := ‹proof›
  hB := hB
  bw := ‹proof›
```

The inputs to this construction are arbitrary positive integers $n,d,B$ and a real $0<\varepsilon<1$, with evidence of those inequalities. It chooses $k=\lceil2/\varepsilon\rceil$ and
$$
w=\max\{B,m_B,m_Q,16384\lceil\log_2(2ndk)\rceil\}.
$$
The two omitted field proofs certify $k\ge2$ and $B\le w$. There is no additional bound on $B$. This choice is part of the mathematical statement. The [programs receive these integers as parameters](NormANN/Spec.lean#L108-L116).

[`NormANN.Shape.standard_width` · BitSpace.lean L104–114](NormANN/BitSpace.lean#L104-L114)

```lean
theorem standard_width {n d B : ℕ} (hn : 0 < n) (hd : 0 < d) (hB : 0 < B)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    let v := standard hn hd hB he he'
    let widthConstant := 16384 + buildProgram.code.size + queryProgram.code.size
    v.w ≤ B+widthConstant*v.bits ∧
    ((v.allWords*v.w:ℕ):ℝ) ≤ (B+widthConstant:ℝ)*((n:ℝ)^(1+ε)*((2*d:ℝ)*v.k)^4096) ∧
    1 ≤ oracleBits d v.k ∧ oracleBits d v.k ≤ 992*Nat.clog 2 (2*d*v.k) ∧
    v.Bounds v.budget ε (2^55) ∧
    ∀ (N : John d) (a : Tuple d → ℤ), Accurate N (oracleBits d v.k) a →
    ∀ P : Fin n → Tuple d, v.Legal P →
      v.Implements buildProgram queryProgram (oracleBits d v.k) v.budget N a P
```

For that shape, let $C_w=16384+m_B+m_Q$. The [conjunction in `standard_width`](NormANN/BitSpace.lean#L106-L114) gives all of the following together.

| Conclusion | Statement | Source |
|---|---|---|
| Width | $w\le B+C_w\lceil\log_2(2ndk)\rceil$ | [Line 108](NormANN/BitSpace.lean#L108) |
| Combined bit count | $Aw\le(B+C_w)n^{1+\varepsilon}(2dk)^{4096}$ | [Line 109](NormANN/BitSpace.lean#L109) |
| Oracle precision | $1\le b\le992\lceil\log_2(2dk)\rceil$ | [Line 110](NormANN/BitSpace.lean#L110) |
| Time, space and approximation | [`Shape.Bounds`](NormANN/Spec.lean#L150-L158) with $C=2^{55}$ | [Line 111](NormANN/BitSpace.lean#L111) |
| End-to-end guarantee | [`Shape.Implements`](NormANN/Spec.lean#L133-L148) for the concrete programs, every admissible $N,a$ and every legal $P$ | [Lines 112–114](NormANN/BitSpace.lean#L112-L114) |

Three constants have different roles. $C_{\rm target}$ is the [witness for the existential theorem](NormANN/Finish.lean#L32-L35). $C_w$ controls the width and bit count in the [chosen-width statement](NormANN/BitSpace.lean#L106-L109). The value $2^{55}$ is the [argument to `Bounds` in that statement](NormANN/BitSpace.lean#L111). The chosen-width statement directly supplies the concrete guarantees at its specified width.

## Assumptions to check against the intended result

| Issue | Exact scope | Source |
|---|---|---|
| Geometry | Supplied coordinates satisfy the two Euclidean comparisons and norm laws | [`John`](NormANN/Spec.lean#L11-L17) |
| Precision | One fixed accurate integer oracle for both phases, with unit cost per request | [`Accurate`](NormANN/Spec.lean#L26-L27), [`tick`](NormANN/Spec.lean#L61-L64), [`Exec`](NormANN/Spec.lean#L83-L91) |
| Input representation | Shared finite dyadic grid, $1\le B\le w$, inclusive endpoints, indexed duplicates allowed | [`Shape`](NormANN/Spec.lean#L32-L42), [`InBox`](NormANN/Spec.lean#L24), [`encoded`](NormANN/Spec.lean#L98-L100) |
| Word width | Enough bits for coordinates and addressing as well as local precision | [`Target`](NormANN/Spec.lean#L162-L170), [`Shape.standard`](NormANN/BitSpace.lean#L78-L93) |
| Query success | Probability at least $99/100$ separately for each fixed promised query | [Completeness](NormANN/Spec.lean#L147-L148) |
| Failure and off-promise behavior | Zero is allowed. Every nonzero reported answer must meet the distance threshold | [Response and soundness](NormANN/Spec.lean#L143-L146) |
| Persistence | Only an initial prefix of ordinary memory must persist. The query cannot write there or read randomness | [`Shape.Implements`](NormANN/Spec.lean#L133-L148), [`Permitted`](NormANN/Spec.lean#L72-L76), [`Shape.Fits`](NormANN/Spec.lean#L123-L128) |
| Cost | Per-run word-RAM bounds, separate bit-space bound at the chosen width, caller supplies encoded inputs | [`Runs`](NormANN/Spec.lean#L93-L95), [`Shape.Bounds`](NormANN/Spec.lean#L150-L158), [`Shape.standard_width`](NormANN/BitSpace.lean#L104-L114) |

The [program appendix](program-definitions.md) completes the definition list for [`Shape.machines`](NormANN/Finish.lean#L11-L15) and [`Shape.standard_width`](NormANN/BitSpace.lean#L104-L114).
