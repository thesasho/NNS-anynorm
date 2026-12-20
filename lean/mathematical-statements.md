# Near-neighbor search in a general norm on a word RAM

## Main theorem

**Theorem A. Uniform near-neighbor search.** [Finish.lean L15](NormANN/Finish.lean#L15) [Spec.lean L162–170](NormANN/Spec.lean#L162-L170)

There exist two finite 16-register programs **Build** and **Query**, a function $b:\mathbb N^2\to\mathbb N$, a function $\mathcal B$ assigning a resource budget to each parameter tuple, and a positive integer $C$ with the following property. All five choices are made **before** choosing the dimension, input size, coordinate precision, word width, norm, oracle or data.

**Parameters.** Take any integers $n,d,B\ge 1$, any real $0<\varepsilon<1$, and set $k=\lceil 2/\varepsilon\rceil$. Take any integer word width

$$
w\ge\max\{B,\ C\lceil\log_2(2ndk)\rceil\}.
$$

Use the precision $b_0=b(d,k)$ and the budget $\mathcal B(n,d,k,B,w)$. The precision satisfies

$$
1\le b_0\le C\lceil\log_2(2dk)\rceil.
$$

**Inputs.** Take any norm $N$ on $\mathbb R^d$ in the supplied coordinates satisfying

$$
\frac{\lVert x\rVert_2}{\sqrt d}\le N(x)\le\lVert x\rVert_2 \qquad(x\in\mathbb R^d).
$$

Fix any function $a:\mathbb Z^d\to\mathbb Z$ satisfying $|a(t)-N(t)|\le 1$ for every integer vector $t$ with $\lVert t\rVert_\infty\le 2^{b_0}$. Both programs have access to this same function. Take any indexed sequence $P=(p_0,\ldots,p_{n-1})$ of points in

$$
G_{B,d}=\left(2^{-B}\mathbb Z\cap[-2^B,2^B]\right)^d.
$$

**Guarantees.** Put $R=2^{46}(1+\lceil\log_4(4d)\rceil)k^2$. For every initial memory containing the encoded data, the following statements hold.

1. On every random memory image, Build halts and returns the length $K$ of a retained memory prefix. The same prefix supports every query $q\in G_{B,d}$.
2. Query takes that prefix and the encoded query. It always halts, preserves the prefix and uses no randomness. Its answer is either failure or an original data index. Altering the remaining memory cannot change the answer.
3. **Soundness.** For every preprocessing image and every legal query, returning $i$ implies $N(q-p_i)\le 5R$. This holds even if no point is within distance one.
4. **Completeness.** For every fixed legal query $q$ satisfying $\min_i N(q-p_i)\le1$, the probability over the uniform preprocessing image that Query returns an index is at least $99/100$.

**Resources.** Let $D=(2dk)^C$. Each run obeys the following limits. A norm request counts as one instruction, in addition to the instructions preparing its arguments and using the result.

| Quantity | Build | Query |
|---|---:|---:|
| Instructions, including final halt | $\le n^{1+\varepsilon}D$ | $\le n^\varepsilon D$ |
| Ordinary memory, in words | $\le n^{1+\varepsilon}D$ | $\le K+D$ |
| Random address range, in words | $\le n^{1+\varepsilon}D$ | $0$ |
| Norm requests | At most the Build step limit | At most the Query step limit |

The budget covers the input and retained regions and satisfies the exact capacity conditions of Definition 5.6. In particular $K\le n^{1+\varepsilon}D$. The approximation satisfies

$$
5R\le C\varepsilon^{-2}\ln(2d).
$$

Theorem A uses the [geometric assumptions](#1-geometry-and-inputs), [randomness law](#2-words-memory-and-probability), [machine model](#3-programs-and-transitions), [execution rules](#4-execution-and-cost), [input convention](#5-encoding-and-capacity) and [quantifiers](#6-the-data-structure-contract) below. [Section 7](#7-explicit-resource-formulas) gives one set of explicit budgets. [Section 8](#8-existence-at-an-explicit-width) states the result in bits for a particular sufficient width. Each source link points to the corresponding declaration or clause in the repository. The programs are specified only by what they must do.

## 1. Geometry and inputs

Write $\mathbb N=\{0,1,\ldots\}$ and $[m]=\{0,\ldots,m-1\}$. Integer intervals of addresses are half open. A logarithm with subscript denotes that base, and $\ln$ denotes the natural logarithm.

**Definition 1.1. Parameter tuple.** [Spec.lean L32–42](NormANN/Spec.lean#L32-L42)

A shape is a tuple $s=(n,d,k,B,w)$ of natural numbers satisfying

$$
n\ge1,\quad d\ge1,\quad k\ge2,\quad B\ge1,\quad B\le w.
$$

The five entries are the number of data indices, dimension, integer approximation parameter, coordinate precision and word width. The relation to $\varepsilon$ and the additional address-width assumption are imposed by the theorems that use them. They are not part of the definition of a shape.

**Definition 1.2. Ambient space.** [Spec.lean L9](NormANN/Spec.lean#L9)

For a dimension $d$, the ambient space is $V_d=\mathbb R^{[d]}$, equipped with Euclidean length $\lVert x\rVert_2=(\sum_{j\in[d]}x_j^2)^{1/2}$.

**Definition 1.3. Admissible norm.** [Spec.lean L11–17](NormANN/Spec.lean#L11-L17) [Function notation](NormANN/Spec.lean#L19)

An admissible norm is a function $N:V_d\to\mathbb R$ satisfying all five conditions below for every $x,y\in V_d$ and $\lambda\in\mathbb R$.

1. $N(x)\le\lVert x\rVert_2$.
2. $\lVert x\rVert_2\le\sqrt d\,N(x)$.
3. $N(x)\ge0$.
4. $N(x+y)\le N(x)+N(y)$.
5. $N(\lambda x)=|\lambda|N(x)$.

These are the entire hypotheses on the geometry. The coordinates are supplied. No algorithm to find a basis or a maximum-volume ellipsoid is assumed.

**Definition 1.4. Integer tuples.** [Spec.lean L21](NormANN/Spec.lean#L21)

The integer representation of a vector is a tuple $z\in Z_d=\mathbb Z^{[d]}$.

**Definition 1.5. Real embedding.** [Spec.lean L22](NormANN/Spec.lean#L22)

For $z\in Z_d$, let $\iota(z)\in V_d$ have coordinates $\iota(z)_j=z_j$, interpreted as real numbers.

**Definition 1.6. Decoding.** [Spec.lean L23](NormANN/Spec.lean#L23)

For $B\in\mathbb N$, define $D_B:Z_d\to V_d$ by $D_B(z)=2^{-B}\iota(z)$.

**Definition 1.7. Integer box.** [Spec.lean L24](NormANN/Spec.lean#L24)

For $h\in\mathbb N$, let $I_h(d)=\{z\in Z_d:\forall j\in[d],\ |z_j|\le 2^h\}$. Both endpoints are included. The data and query grid is $G_{B,d}=D_B(I_{2B}(d))$.

**Definition 1.8. Legal data.** [Reduction.lean L17](NormANN/Reduction.lean#L17) [Data hypothesis](NormANN/Spec.lean#L168-L170)

For a shape $s$, an encoded data set is a function $z:[n]\to Z_d$. It is legal if $z_i\in I_{2B}(d)$ for every $i\in[n]$. Its data point at index $i$ is $p_i=D_B(z_i)$. Distinct indices may represent the same point.

**Definition 1.9. Legal queries and distance tests.** [Spec.lean L130–131](NormANN/Spec.lean#L130-L131) [Query domain](NormANN/Spec.lean#L140-L148)

For the same shape, a query tuple $y$ is legal if $y\in I_{2B}(d)$. For $i\in[n]$, a real threshold $r$, and an admissible norm $N$, write

$$
\operatorname{Close}(y,i,r)
\quad\Longleftrightarrow\quad
N\big(D_B(y)-D_B(z_i)\big)\le r.
$$

A promised query has at least one witness $i$ with $\operatorname{Close}(y,i,1)$.

**Definition 1.10. Accurate oracle.** [Spec.lean L26–27](NormANN/Spec.lean#L26-L27)

For an admissible $N$ and an integer precision $b\ge0$, an oracle is a fixed total function $a:Z_d\to\mathbb Z$. It is accurate at $b$ if

$$
\forall t\in I_b(d),\qquad |a(t)-N(\iota(t))|\le1.
$$

Equivalently, for $v=2^{-b}\iota(t)$ on the dyadic grid in $[-1,1]^d$, the interpreted answer $2^{-b}a(t)$ differs from $N(v)$ by at most $2^{-b}$. Errors may have either sign. There is no assumption about values outside the box, unbiasedness, or consistency across different precisions. A given argument always receives the same reply.

**Proposition 1.11. Existence of an accurate function.** [Examples.lean L40](NormANN/Examples.lean#L40)

For every dimension $d$, admissible $N$ and $b\in\mathbb N$, there exists a function $a:Z_d\to\mathbb Z$ accurate at $b$. This statement gives no time or space bound for computing $a$.

**Definition 1.12. Number of scales.** [Spec.lean L29](NormANN/Spec.lean#L29)

For $d\ge1$, define $L(d)=1+\lceil\log_4(4d)\rceil$.

**Definition 1.13. Search radius.** [Spec.lean L30](NormANN/Spec.lean#L30)

For $d\ge1$ and $k\ge2$, define $R(d,k)=2^{46}L(d)k^2$. The answer threshold in Theorem A is $5R(d,k)$. The promise threshold is one.

## 2. Words, memory and probability

Fix a word width $w\ge1$ throughout the machine description. Write $U$ for the number of possible words.

**Definition 2.1. Modulus.** [Word.lean L8](vendor/WordRam/Word.lean#L8)

$U=2^w$.

**Definition 2.2. Words.** [Word.lean L6](vendor/WordRam/Word.lean#L6)

A word is a string of $w$ bits. Identify the word set $\mathcal W_w$ with $[U]$ by unsigned value. Its signed interpretation is

$$
\operatorname{signed}_w(x)=
\begin{cases}
x & 0\le x<U/2,\\
x-U & U/2\le x<U.
\end{cases}
$$

**Definition 2.3. Addresses.** [Word.lean L7](vendor/WordRam/Word.lean#L7)

An address is a word interpreted as an unsigned integer. The address set is $[U]$.

**Definition 2.4. Conversion and arithmetic.** [Word.lean L10](vendor/WordRam/Word.lean#L10) [Arithmetic](vendor/WordRam/Word.lean#L46-L58)

Write $\langle x\rangle_w$ for the word with unsigned value $x\bmod U$. This notation also denotes the two's-complement encoding of a signed integer. Addition, subtraction and multiplication of words return the low $w$ bits of the integer result.

**Definition 2.5. Unsigned remainder.** [Word.lean L14](vendor/WordRam/Word.lean#L14) [Zero divisor](vendor/WordRam/Word.lean#L62)

For words $x,y$, the remainder is $x\bmod y$ using unsigned values when $y>0$. When $y=0$ it is $x$.

**Definition 2.6. Logical right shift.** [Word.lean L18–19](vendor/WordRam/Word.lean#L18-L19) [Large shifts](vendor/WordRam/Word.lean#L31-L32)

For words $x,h$, right shift returns $\lfloor x/2^h\rfloor$ using the full unsigned count $h$. The result is zero for $h\ge w$.

**Definition 2.7. Ordinary memory.** [Memory.lean L5](vendor/WordRam/Memory.lean#L5)

An ordinary memory $m$ is a total function $[U]\to\mathcal W_w$. Its values may change during execution.

**Definition 2.8. Random memory.** [Memory.lean L6](vendor/WordRam/Memory.lean#L6)

A random image $\rho$ is also a total function $[U]\to\mathcal W_w$. It is passed separately and remains fixed for an entire run. Write $\Omega_w=\mathcal W_w^{[U]}$ for the set of all images.

**Definition 2.9. Updating a function.** [Memory.lean L8–9](vendor/WordRam/Memory.lean#L8-L9)

For a function $f:X\to Y$, $i\in X$ and $v\in Y$, the update $f[i\leftarrow v]$ takes value $v$ at $i$ and $f(j)$ at every $j\ne i$. This convention applies to both memory and registers.

**Definition 2.10. Word enumeration.** [Random.lean L16–20](vendor/WordRam/Random.lean#L16-L20) [Random.lean L22–23](vendor/WordRam/Random.lean#L22-L23)

The enumeration of $\mathcal W_w$ is the bijection taking a word to its unsigned value in $[U]$. The inverse takes an element of $[U]$ to its $w$-bit representation. Every word occurs once.

**Definition 2.11. Finite mean.** [Finite.lean L16](vendor/Probability/Finite.lean#L16)

For a nonempty finite set $X$ and $f:X\to\mathbb R$, the uniform mean is

$$
\mathbb E_{X}(f)=\frac{\sum_{x\in X}f(x)}{|X|}.
$$

The repository defines the same quotient for the empty set using the convention $0/0=0$.

**Definition 2.12. Probability.** [Finite.lean L18](vendor/Probability/Finite.lean#L18) [Event used in the theorem](NormANN/Spec.lean#L147-L148)

For an event $E\subseteq X$ on a finite set, $\Pr_X(E)=\mathbb E_{X}(\mathbf{1}_E)$. In the search theorem $X=\Omega_w$, so

$$
\Pr_\rho(E)=\frac{1}{U^U}\sum_{\rho\in\Omega_w}\mathbf{1}_E(\rho).
$$

Thus the random words at distinct addresses are independent and uniform. Two reads of one address return the same word. The probability includes images at all addresses, even when only a small prefix may be read.

## 3. Programs and transitions

In this section $r$ is the number of physical registers. The search programs use $r=16$. The instructions below specify the operations available to any program in the model.

**Definition 3.1. Register indices.** [Program.lean L5](vendor/WordRam/Program.lean#L5)

The register indices are $[r]$.

**Definition 3.2. Register file.** [Program.lean L6](vendor/WordRam/Program.lean#L6)

A register file is a function $g:[r]\to\mathcal W_w$.

**Definition 3.3. Operands.** [Program.lean L8–11](vendor/WordRam/Program.lean#L8-L11)

An operand is either an index of a register or an immediate natural number written into the program.

**Definition 3.4. Operand values.** [Program.lean L13–15](vendor/WordRam/Program.lean#L13-L15)

In register file $g$, register operand $j$ has value $g(j)$ and immediate operand $a$ has value $\langle a\rangle_w$. All operands of an instruction are evaluated in the state before the instruction.

**Definition 3.5. Comparisons.** [Program.lean L17–19](vendor/WordRam/Program.lean#L17-L19) [Program.lean L21–26](vendor/WordRam/Program.lean#L21-L26)

The four available predicates on words are $=$, $\ne$, $<$ and $\le$. They compare unsigned values.

**Definition 3.6. Instruction array.** [Program.lean L28–43](vendor/WordRam/Program.lean#L28-L43) [Program.lean L45](vendor/WordRam/Program.lean#L45)

An ordinary program is a finite array of the instructions in Definition 3.13. Its length is its number of instructions. Positions start at zero. Direct control-flow targets are natural numbers.

**Definition 3.7. Search program.** [Spec.lean L49–51](NormANN/Spec.lean#L49-L51)

A search program $\pi$ consists of an ordinary 16-register instruction array and a finite list of positions eligible to request the norm oracle. Write $|\pi|$ for the array length. Both the array and the list are fixed when the program is chosen.

**Definition 3.8. Machine state.** [Machine.lean L6–9](vendor/WordRam/Machine.lean#L6-L9) [Spec.lean L53](NormANN/Spec.lean#L53)

A state is a triple $\sigma=(j,g,m)$ consisting of a program counter $j\in\mathbb N$, a register file and an ordinary memory. The counter is a natural number. The random image and oracle are separate parameters of the transition rule.

**Definition 3.9. Initial state.** [Machine.lean L11–12](vendor/WordRam/Machine.lean#L11-L12)

The initial state with registers $g$ and memory $m$ is $(0,g,m)$.

**Definition 3.10. Register assignment.** [Machine.lean L16–17](vendor/WordRam/Machine.lean#L16-L17)

Assigning the word $v$ to register $i$ with ordinary fall-through changes $(j,g,m)$ to $(j+1,g[i\leftarrow v],m)$.

**Definition 3.11. Access event.** [Machine.lean L19–23](vendor/WordRam/Machine.lean#L19-L23)

An event is an ordinary read, ordinary write or random read. It records the address and the value read or written. A transition may also carry no event.

**Definition 3.12. Outcome of one step.** [Machine.lean L37–39](vendor/WordRam/Machine.lean#L37-L39) [Machine.lean L41–44](vendor/WordRam/Machine.lean#L41-L44)

A step returns one of three outcomes.

* Continue with a new state and an optional access event.
* Halt in the current state.
* Fault at an invalid program counter.

**Definition 3.13. Ordinary step.** [Machine.lean L52–73](vendor/WordRam/Machine.lean#L52-L73)

Fix an instruction array, random image $\rho$ and state $(j,g,m)$. A fetch outside the array faults at $j$. Otherwise the following table applies. Here $x,y$ denote evaluated operand values, $i$ a destination register, $h$ a direct target and $u$ an evaluated address. Unless specified otherwise, execution advances to $j+1$, emits no access event and leaves unmentioned components unchanged.

| Instruction | Effect | Source |
|---|---|---|
| Move | Assign $x$ to $i$ | [Move](vendor/WordRam/Machine.lean#L56) |
| Add, subtract, multiply | Assign $\langle x+y\rangle_w$, $\langle x-y\rangle_w$ or $\langle xy\rangle_w$ to $i$ | [Arithmetic](vendor/WordRam/Machine.lean#L57-L59) |
| Remainder, right shift | Assign the result from Definition 2.5 or 2.6 to $i$ | [Unsigned operations](vendor/WordRam/Machine.lean#L60-L61) |
| Ordinary load | Assign $m(u)$ to $i$ and emit an ordinary read of $(u,m(u))$ | [Load](vendor/WordRam/Machine.lean#L62) |
| Ordinary store | Replace $m$ by $m[u\leftarrow x]$ and emit an ordinary write of $(u,x)$ | [Store](vendor/WordRam/Machine.lean#L63-L65) |
| Random load | Assign $\rho(u)$ to $i$ and emit a random read of $(u,\rho(u))$ | [Random load](vendor/WordRam/Machine.lean#L66) |
| Conditional branch | Set the counter to $h$ when the comparison holds and to $j+1$ otherwise | [Branch](vendor/WordRam/Machine.lean#L67-L68) |
| Direct jump | Set the counter to $h$ | [Jump](vendor/WordRam/Machine.lean#L69) |
| Subroutine call | Assign $\langle j+1\rangle_w$ to the link register and set the counter to $h$ | [Subroutine call](vendor/WordRam/Machine.lean#L70-L71) |
| Indirect jump | Set the counter to the unsigned value $x$ | [Indirect jump](vendor/WordRam/Machine.lean#L72) |
| Halt | Return the halt outcome | [Halt](vendor/WordRam/Machine.lean#L73) |

**Definition 3.14. Oracle argument.** [Spec.lean L55–56](NormANN/Spec.lean#L55-L56)

For a 16-register state $\sigma=(j,g,m)$ and dimension $d$, put $p=g(0)$ in unsigned notation. The integer argument $t(\sigma)\in Z_d$ is given by

$$
t(\sigma)_i=\operatorname{signed}_w\big(m(\langle p+i\rangle_w)\big)
\qquad (i\in[d]).
$$

**Definition 3.15. Oracle position.** [Spec.lean L58–59](NormANN/Spec.lean#L58-L59)

A counter $j$ is an oracle position of $\pi$ exactly when $j$ occurs in the program's designated list and the instruction fetched there is a halt. Write $\chi_\pi(j)=1$ in this case and $0$ otherwise.

**Definition 3.16. Step with the norm oracle.** [Spec.lean L61–64](NormANN/Spec.lean#L61-L64)

Fix $\pi$, a function $a:Z_d\to\mathbb Z$, a random image $\rho$ and a state $\sigma=(j,g,m)$. If $\chi_\pi(j)=0$, use Definition 3.13. If $\chi_\pi(j)=1$, continue with

$$
\big(j+1,\ g[0\leftarrow\langle a(t(\sigma))\rangle_w],\ m\big)
$$

and no access event. Definition 4.3 separately checks the entire argument buffer and the signed reply. A subroutine call in the instruction table does not invoke the norm oracle.

## 4. Execution and cost

**Definition 4.1. Limits for one invocation.** [Spec.lean L66–70](NormANN/Spec.lean#L66-L70)

A limit record is a quadruple $\ell=(M,D,T,O)\in\mathbb N^4$. The entries bound the ordinary address range in words, random address range in words, steps and norm requests respectively. The address bounds count the lengths of accessible prefixes, including any gaps between accessed cells.

**Definition 4.2. Permitted event.** [Spec.lean L72–76](NormANN/Spec.lean#L72-L76)

Fix limits $\ell=(M,D,T,O)$ and a protected prefix length $h\in\mathbb N$. An absent event is permitted. An event at unsigned address $u$ is permitted exactly under the corresponding condition.

| Event | Allowed addresses |
|---|---|
| Ordinary read | $0\le u<M$ |
| Ordinary write | $h\le u<M$ |
| Random read | $0\le u<D$ |

**Definition 4.3. Legal oracle request.** [Spec.lean L78–80](NormANN/Spec.lean#L78-L80)

Fix $b,d,w,M$, a function $a:Z_d\to\mathbb Z$ and a state $\sigma$. Let $p$ be the unsigned value of register zero and $t=t(\sigma)$. A request is legal exactly when

$$
p+d\le M,\qquad t\in I_b(d),\qquad
\operatorname{signed}_w(\langle a(t)\rangle_w)=a(t).
$$

In particular, exact signed representation of every requested reply is a requirement on the execution. The accuracy assumption on the oracle is still just Definition 1.10.

**Definition 4.4. Execution with exact charges.** [Spec.lean L83–91](NormANN/Spec.lean#L83-L91)

Fix a program $\pi$, oracle $a$, random image $\rho$, precision $b$, protected length $h$ and limits $\ell$. Write

$$
\sigma\xrightarrow[\pi,a,\rho,b,h,\ell]{m,c}\tau
$$

when the machine starting at $\sigma$ ends at $\tau$ after exactly $m$ steps and $c$ norm requests. This is the least relation with the following two rules, using the step of Definition 3.16.

1. **Halt.** If the step at $\sigma$ halts, the final state is $\sigma$ and the charges are $(1,0)$.
2. **Continue.** Suppose the step at $\sigma$ with counter $j$ continues to $\sigma'$ with a permitted event. If $\chi_\pi(j)=1$, also require a legal oracle request at $\sigma$. If the execution from $\sigma'$ to $\tau$ has charges $(m,c)$ with the same fixed parameters, then the execution from $\sigma$ to $\tau$ has charges $(m+1,c+\chi_\pi(j))$.

There is no successful finite execution for a fault or an infinite run. An oracle step costs one instruction and one request. Instructions that construct the argument or consume the result are charged normally. The model includes no extra charge for the oracle's internal work, its storage, or the individual reads internal to a request.

**Definition 4.5. Bounded run.** [Spec.lean L93–95](NormANN/Spec.lean#L93-L95)

For the parameters of Definition 4.4 and $\ell=(M,D,T,O)$, write

$$
\operatorname{Run}(\pi,a,\rho,b,h,\ell,\sigma,\tau)
\quad\Longleftrightarrow\quad
\exists m,c\in\mathbb N,\quad
\sigma\xrightarrow[\pi,a,\rho,b,h,\ell]{m,c}\tau
\ \land\ m\le T\ \land\ c\le O.
$$

The following four propositions apply to arbitrary executions in this model. They require no promise about the data, query or accuracy of the oracle.

**Proposition 4.6. Uniqueness.** [Machine.lean L9–10](NormANN/Machine.lean#L9-L10)

Fix all parameters in Definition 4.4 and an initial state $\sigma$. If two executions end at $\tau,\tau'$ with charges $(m,c),(m',c')$, then $\tau=\tau'$, $m=m'$ and $c=c'$.

**Proposition 4.7. Preservation of memory.** [Machine.lean L22–23](NormANN/Machine.lean#L22-L23)

For any execution from $\sigma$ to $\tau$ with protected length $h$ and ordinary limit $M$, the two ordinary memories agree at each address $u$ satisfying $u<h$ or $M\le u$.

**Proposition 4.8. Independence from a disabled random image.** [Machine.lean L42–43](NormANN/Machine.lean#L42-L43)

If an execution with random image $\rho$ has random limit $D=0$, replacing $\rho$ by any image $\rho'$ of the same width yields an execution with the same initial state, terminal state and charges, with every other parameter unchanged.

**Proposition 4.9. Calls are charged.** [Launch.lean L6–7](NormANN/Launch.lean#L6-L7)

For every execution with charges $(m,c)$, one has $c\le m$.

## 5. Encoding and capacity

Fix a shape $s=(n,d,k,B,w)$ and $U=2^w$.

**Definition 5.1. Coordinate encoding.** [Spec.lean L98–100](NormANN/Spec.lean#L98-L100)

For $z\in\mathbb Z$, define the four-word encoding $E_w(z)$ in order by

$$
E_w(z)=\left(
\mathbf{1}_{\{z<0\}},\quad
|z|\bmod U,\quad
\left\lfloor |z|/U\right\rfloor\bmod U,\quad
\left\lfloor |z|/U^2\right\rfloor\bmod U
\right).
$$

The sign word is followed by the magnitude digits, least significant first. The last digit covers the boundary $|z|=2^{2w}$ when $B=w$. Oracle arguments use the different signed representation of Definition 3.14.

**Definition 5.2. Storing a point.** [Spec.lean L102–103](NormANN/Spec.lean#L102-L103)

For ordinary memory $m$, base $p\in\mathbb N$ and $z\in Z_d$, write $\operatorname{Point}(m,p,z)$ when

$$
\forall i\in[d],\ \forall r\in[4],\qquad
m(\langle p+4i+r\rangle_w)=E_w(z_i)_r.
$$

**Definition 5.3. Entry state.** [Spec.lean L108–116](NormANN/Spec.lean#L108-L116)

For a retained length $h$ and ordinary memory $m$, let $\operatorname{Start}_s(h,m)$ be the state with counter zero, memory $m$ and the following 16 registers in order, each reduced modulo $U$.

$$
(n,d,k,B,w,h,0,0,0,0,0,0,0,0,0,0).
$$

The caller supplies $k$. Neither $\varepsilon$ nor the real norm is placed in a register.

**Definition 5.4. Input and output convention.** [Build](NormANN/Spec.lean#L135-L139) [Query](NormANN/Spec.lean#L140-L144)

Build starts with $h=0$ and a memory containing $\operatorname{Point}(m,4di,z_i)$ for every $i\in[n]$. It returns the retained length $K$ in register zero. Query starts with fresh registers, $h=K$ and the query at base $K$. Its logical output belongs to $\{\bot\}\cup[n]$, with $\bot$ denoting failure. The word returned in register zero must be

$$
\operatorname{code}_w(\bot)=0,\qquad
\operatorname{code}_w(i)=\langle i+1\rangle_w.
$$

The cost of an invocation starts at its entry state. Supplying the initial encoded points is a precondition.

**Definition 5.5. Budget for the data structure.** [Spec.lean L118–121](NormANN/Spec.lean#L118-L121)

A budget is a triple $\mathcal B=(\ell_{\mathrm b},K,\ell_{\mathrm q})$ of Build limits, retained word count and Query limits. Write $\ell_i=(M_i,D_i,T_i,O_i)$ for $i\in\{\mathrm b,\mathrm q\}$. The first $K$ ordinary words constitute the retained index.

**Definition 5.6. Capacity conditions.** [Spec.lean L123–128](NormANN/Spec.lean#L123-L128)

For programs $\pi_{\mathrm b},\pi_{\mathrm q}$ and a budget as above, the shape and budget fit precisely when all the following inequalities and equalities hold.

$$
\begin{aligned}
|\pi_{\mathrm b}|,\ |\pi_{\mathrm q}|,\ n,\ d,\ k &< U,\\
4dn &\le M_{\mathrm b},\\
K &\le M_{\mathrm b}<U,\\
D_{\mathrm b}&\le U,\\
K+4d&\le M_{\mathrm q}<U,\\
D_{\mathrm q}&=0.
\end{aligned}
$$

The bound on the Build random range allows equality with $U$. Both ordinary limits are strictly smaller than $U$. The mathematical step and call counts have no requirement to fit in one word.

## 6. The data structure contract

**Definition 6.1. Correct implementation.** [Spec.lean L133–148](NormANN/Spec.lean#L133-L148)

Fix a shape $s$, two programs $\pi_{\mathrm b},\pi_{\mathrm q}$, precision $b$, budget $(\ell_{\mathrm b},K,\ell_{\mathrm q})$, admissible norm $N$, oracle $a:Z_d\to\mathbb Z$ and indexed tuples $z:[n]\to Z_d$. Theorem A applies this definition to accurate oracles and legal data.

The programs implement the data structure on these inputs if the capacity conditions of Definition 5.6 hold and the following requirement holds for **every** ordinary memory $m_0$ with $\operatorname{Point}(m_0,4di,z_i)$ for all $i\in[n]$.

[For this initial memory](NormANN/Spec.lean#L135-L137), there exists a single function

$$
A:\Omega_w\times Z_d\longrightarrow \{\bot\}\cup[n]
$$

satisfying clauses 6.1a–6.1d together. The function describes the logical answer. Neither program receives this function as an input.

**6.1a. Build must terminate on every image.** [Source](NormANN/Spec.lean#L138-L139)

For every $\rho\in\Omega_w$ there exists a terminal state $I=(j_I,g_I,m_I)$ with

$$
\begin{aligned}
&\operatorname{Run}(\pi_{\mathrm b},a,\rho,b,0,\ell_{\mathrm b},
                 \operatorname{Start}_s(0,m_0),I),\\
&g_I(0)=\langle K\rangle_w.
\end{aligned}
$$

The state $I$ must also satisfy clause 6.1b for every legal query. It is chosen before the query.

**6.1b. Query must work after arbitrary changes outside the retained prefix.** [Source](NormANN/Spec.lean#L140-L144)

For the same $\rho,I$, take **any** $y\in I_{2B}(d)$, any ordinary memory $m$ satisfying

$$
\big(\forall u\in[K],\ m(u)=m_I(u)\big)
\quad\land\quad
\operatorname{Point}(m,K,y),
$$

and any second random image $\rho'\in\Omega_w$. There exists a terminal state $\tau=(j_f,g_f,m_f)$ such that

$$
\begin{aligned}
&\operatorname{Run}(\pi_{\mathrm q},a,\rho',b,K,\ell_{\mathrm q},
                 \operatorname{Start}_s(K,m),\tau),\\
&g_f(0)=\operatorname{code}_w(A(\rho,y)).
\end{aligned}
$$

There are no further restrictions on $m$. In particular, none of Build's registers or temporary memory is required to survive. The answer is independent of $\rho'$ and of the contents of $m$ outside the prefix and query. The protected length is $K$, and $D_{\mathrm q}=0$.

**6.1c. Soundness.** [Source](NormANN/Spec.lean#L145-L146)

For every $\rho\in\Omega_w$, every $y\in I_{2B}(d)$ and every $i\in[n]$,

$$
A(\rho,y)=i\quad\Longrightarrow\quad
\operatorname{Close}(y,i,5R(d,k)).
$$

**6.1d. Completeness.** [Source](NormANN/Spec.lean#L147-L148)

For every $y\in I_{2B}(d)$,

$$
\big(\exists i\in[n],\ \operatorname{Close}(y,i,1)\big)
\quad\Longrightarrow\quad
\Pr_{\rho\in\Omega_w}\!\left[A(\rho,y)\ne\bot\right]\ge\frac{99}{100}.
$$

Only this last clause requires a witness. The probability is taken separately for each query fixed independently of the preprocessing image. It gives no simultaneous guarantee for all queries.

**Definition 6.2. Resource and approximation inequalities.** [Spec.lean L150–158](NormANN/Spec.lean#L150-L158)

Given a shape $s$, budget $\mathcal B$, real $\varepsilon$ and natural $C$, write $\operatorname{Bounds}(s,\mathcal B,\varepsilon,C)$ for the conjunction below. Put $D=(2dk)^C$.

$$
\begin{aligned}
T_{\mathrm b}&\le n^{1+\varepsilon}D,&
M_{\mathrm b}&\le n^{1+\varepsilon}D,\\
D_{\mathrm b}&\le n^{1+\varepsilon}D,&
O_{\mathrm b}&\le T_{\mathrm b},\\
T_{\mathrm q}&\le n^\varepsilon D,&
O_{\mathrm q}&\le T_{\mathrm q},\\
M_{\mathrm q}&\le K+D,&
5R(d,k)&\le C\varepsilon^{-2}\ln(2d).
\end{aligned}
$$

All comparisons to real quantities use real values of the integer counts. The reciprocal at zero is defined to be zero in this predicate. All applications here have $\varepsilon>0$. The limit on Query ordinary memory includes the query input. The limit on Build ordinary memory includes the original data.

**Statement 6.3. Quantifier order of Theorem A.** [Spec.lean L162–170](NormANN/Spec.lean#L162-L170) [Finish.lean L15](NormANN/Finish.lean#L15)

There exist $\pi_{\mathrm b},\pi_{\mathrm q},b,\mathcal B,C$ with $C>0$ such that for **every** shape $s$ and real $\varepsilon$ with

$$
0<\varepsilon<1,\qquad k=\lceil2/\varepsilon\rceil,\qquad
C\lceil\log_2(2ndk)\rceil\le w,
$$

all three conclusions hold.

1. $1\le b(d,k)\le C\lceil\log_2(2dk)\rceil$.
2. $\operatorname{Bounds}(s,\mathcal B(s),\varepsilon,C)$ holds.
3. For every admissible $N$, every $a$ accurate at $b(d,k)$ and every legal $z$, the same programs satisfy Definition 6.1 at precision $b(d,k)$ with budget $\mathcal B(s)$.

In particular $b$ can depend only on $d,k$. The budget may depend on all five shape parameters. Neither may depend on $N,a,z$, the initial memory, randomness or query. Within the execution clauses the order, with the domain restrictions of Definition 6.1 understood, is

$$
\forall m_0\ \exists A\ \forall\rho\ \exists I\quad
\forall y\ \forall m\ \forall\rho'\ \exists \tau.
$$

The same $A$ must satisfy the two correctness clauses. It may depend on $m_0$.

## 7. Explicit resource formulas

All definitions in this section use an arbitrary shape from Definition 1.1. They specify one possible precision and budget for the existential result. The letters $L$ and $R$ have the meanings in Definitions 1.12 and 1.13. These numerical quantities are independent of the norm, data and random image.

### Precision and addressing

**Definition 7.1. Local bit parameter.** [Tuning.lean L6](NormANN/Tuning.lean#L6)

$u=30+\lceil\log_2(dk)\rceil$.

**Definition 7.2. Numerical scale.** [Tuning.lean L7](NormANN/Tuning.lean#L7) [Arena.lean L12](NormANN/Arena.lean#L12)

$W=2^u$. The lowercase $w$ continues to denote the physical word width in bits.

**Definition 7.3. Oracle precision.** [Reduction.lean L9](NormANN/Reduction.lean#L9)

$b_{\star}(d,k)=32u$.

**Definition 7.4. Address parameter.** [Width.lean L5](NormANN/Width.lean#L5) [Width.lean L6](NormANN/Width.lean#L6)

The base quantity for addressing is $2ndk$. Write $\lambda(s)=\lceil\log_2(2ndk)\rceil$.

**Definition 7.5. Sufficient room for the arithmetic and addresses.** [Width.lean L39](NormANN/Width.lean#L39)

The room condition is $16384\,\lambda(s)\le w$. The sufficient conditions for execution in Theorem B also include two fixed program lengths.

### Repetition and storage counts

**Definition 7.6. Height allowance.** [Tree.lean L7](NormANN/Tree.lean#L7)

$H=4096\lceil\log_2 n\rceil+1$.

**Definition 7.7. Repetition unit.** [Forest.lean L7](NormANN/Forest.lean#L7)

Writing $e=\lceil\log_2 n\rceil$, define

$$
V=2^{\lfloor(e+k-1)/k\rfloor}=2^{\lceil e/k\rceil}.
$$

**Definition 7.8. Number of copies.** [Forest.lean L8](NormANN/Forest.lean#L8)

$F=7V$. In particular $F=7$ when $n=1$.

**Definition 7.9. Maximum trials per node.** [CappedTrials.lean L74](CappedTrials.lean#L74)

$J=4096(14+\lfloor\log_2 k\rfloor+1)$.

**Definition 7.10. Words per sample.** [Random.lean L7–8](NormANN/Random.lean#L7-L8)

$S=L(d)W^{14}(20u)d+L(d)d$.

**Definition 7.11. Reserved random address range.** [Random.lean L9–10](NormANN/Random.lean#L9-L10)

$D_{\star}=FHJ(1+S)$ words. This counts the entire reserved range, including draws that a particular run may skip.

**Definition 7.12. Record length.** [Records.lean L5](NormANN/Records.lean#L5)

$G=3+S$ words per record.

**Definition 7.13. Space per copy.** [Records.lean L6](NormANN/Records.lean#L6)

$Y=4nG$ words.

**Definition 7.14. Region boundaries.** [Records.lean L7](NormANN/Records.lean#L7)

The boundary at index $i\in\mathbb N$ is $r_i=4dn+Yi$. For $0\le i<F$ this is the base of copy $i$.

**Definition 7.15. Retained length.** [Records.lean L8](NormANN/Records.lean#L8) [Arena.lean L11](NormANN/Arena.lean#L11)

$K_{\star}=r_F=4dn+4nF(3+S)$ words, including the data.

### Per-phase limits

**Definition 7.16. Scratch allowance.** [Arena.lean L13](NormANN/Arena.lean#L13)

$X=W^{32}$ words.

**Definition 7.17. Number of rounds in the time budget.** [Arena.lean L14](NormANN/Arena.lean#L14)

$Z=FH$.

**Definition 7.18. Work allowance.** [Arena.lean L15](NormANN/Arena.lean#L15)

$T_{\star}=ZW^{128}$ instructions.

**Definition 7.19. Ordinary memory allowances.** [Arena.lean L26](NormANN/Arena.lean#L26)

The Build and Query limits in words are

$$
M_{\mathrm b}^{\star}=K_{\star}+18n+d+X,\qquad
M_{\mathrm q}^{\star}=K_{\star}+5d+X.
$$

**Definition 7.20. Explicit budget.** [Arena.lean L28–30](NormANN/Arena.lean#L28-L30)

In the order ordinary words, random words, steps, norm requests, set

$$
\begin{aligned}
\ell_{\mathrm b}^{\star}&=(M_{\mathrm b}^{\star},D_{\star},nT_{\star},nT_{\star}),\\
\ell_{\mathrm q}^{\star}&=(M_{\mathrm q}^{\star},0,T_{\star},T_{\star}),\\
\mathcal B_{\star}(s)&=(\ell_{\mathrm b}^{\star},K_{\star},\ell_{\mathrm q}^{\star}).
\end{aligned}
$$

### Numerical guarantees

**Proposition 7.21. Precision bound.** [Source](NormANN/Width.lean#L67-L69)

For every shape, $1\le b_{\star}(d,k)\le992\lceil\log_2(2dk)\rceil$.

**Proposition 7.22. Work bound.** [Growth.lean L62–63](NormANN/Growth.lean#L62-L63)

For every shape and real $\varepsilon>0$ with $k=\lceil 2/\varepsilon\rceil$,

$$
T_{\star}\le n^\varepsilon(2dk)^{4096}.
$$

**Proposition 7.23. Approximation bound.** [Source](NormANN/Approximation.lean#L27-L29)

For every shape, real $0<\varepsilon<1$ with $k=\lceil2/\varepsilon\rceil$ and integer $C\ge2^{55}$,

$$
5R(d,k)\le C\varepsilon^{-2}\ln(2d).
$$

**Proposition 7.24. Joint budget bound.** [Approximation.lean L47–48](NormANN/Approximation.lean#L47-L48)

For every shape, real $0<\varepsilon<1$ with $k=\lceil2/\varepsilon\rceil$ and integer $C\ge2^{55}$, one has $\operatorname{Bounds}(s,\mathcal B_{\star}(s),\varepsilon,C)$, with all eight inequalities of Definition 6.2. This numerical statement has no extra width hypothesis.

## 8. Existence at an explicit width

**Theorem B. A uniform pair of programs for the explicit budget.** [Finish.lean L7–11](NormANN/Finish.lean#L7-L11)

There exist two fixed 16-register programs $\pi_{\mathrm b},\pi_{\mathrm q}$ with respective instruction counts $m_{\mathrm b},m_{\mathrm q}$ such that the following holds for every shape satisfying

$$
w\ge\max\{16384\,\lambda(s),\,m_{\mathrm b},\,m_{\mathrm q}\}.
$$

For every admissible norm $N$, every oracle $a$ accurate at $b_{\star}(d,k)$ and every legal data set, this pair implements the data structure in the sense of Definition 6.1 with precision $b_{\star}(d,k)$ and budget $\mathcal B_{\star}(s)$. No relation to $\varepsilon$ is required for this statement. The comparison of program lengths directly to $w$ is a sufficient hypothesis for this theorem. The capacity conditions in Definition 5.6 compare the lengths to $2^w$.

The witnesses are the compiled [Build](NormANN/Source/Proof/BuildImage.lean#L10-L12) and [Query](NormANN/Source/Proof/QueryImage.lean#L10-L12) programs, with $m_{\mathrm b}=6340$ and $m_{\mathrm q}=5015$. The [source contracts](program-definitions.md) include the stack operations in the time and space budgets. The permanent stacks use at most 345 and 244 words respectively. Build releases its 65-word sizing stack before using the permanent stack. For these programs [Theorem A holds with $C=2^{55}$](NormANN/Source/Correctness.lean#L20-L34).

**Definition 8.1. Combined word count.** [BitCost.lean L8](NormANN/BitCost.lean#L8)

For any shape let

$$
A_{\mathrm{words}}(s)=M_{\mathrm b}^{\star}+M_{\mathrm q}^{\star}+D_{\star}+16.
$$

This sum charges both ordinary memories, the entire reserved Build random range and 16 registers. It counts the retained region twice. It excludes the fixed program text and the oracle's own representation.

**Proposition 8.2. Conversion to bits.** [BitCost.lean L64–66](NormANN/BitCost.lean#L64-L66)

For every shape, real $\varepsilon>0$ with $k=\lceil2/\varepsilon\rceil$, and $C'\in\mathbb N$ satisfying the **upper** width bound $w\le B+C'\lambda(s)$,

$$
w A_{\mathrm{words}}(s)
\le (B+C')\,n^{1+\varepsilon}(2dk)^{4096}.
$$

This condition is used to bound the size of the words in bits. Theorem A imposes only lower bounds on $w$.

**Definition 8.3. Chosen width.** [BitSpace.lean L6–8](NormANN/BitSpace.lean#L6-L8)

For the fixed pair of programs in Theorem B, take any positive integers $n,d,B$ and any real $0<\varepsilon<1$. Let $k=\lceil2/\varepsilon\rceil$ and choose

$$
w_{\star}=\max\{B,m_{\mathrm b},m_{\mathrm q},16384\lceil\log_2(2ndk)\rceil\},
\qquad s_{\star}=(n,d,k,B,w_{\star}).
$$

**Theorem C. Simultaneous guarantees at the chosen width.** [BitSpace.lean L12–22](NormANN/BitSpace.lean#L12-L22)

There exists a single pair of programs as in Theorem B for which the following conclusions hold together. For every choice of positive integers $n,d,B$ and every real $0<\varepsilon<1$, take $s_{\star}$ from Definition 8.3 and put $C_w=16384+m_{\mathrm b}+m_{\mathrm q}=27739$.

1. **Width.** $w_{\star}\le B+C_w\lambda(s_{\star})$.
2. **Space in bits.** $w_{\star} A_{\mathrm{words}}(s_{\star})\le(B+C_w)n^{1+\varepsilon}(2dk)^{4096}$.
3. **Precision.** $1\le b_{\star}(d,k)\le992\lceil\log_2(2dk)\rceil$.
4. **Resources and approximation.** $\operatorname{Bounds}(s_{\star},\mathcal B_{\star}(s_{\star}),\varepsilon,2^{55})$ holds.
5. **Behavior.** For every admissible $N$, every oracle accurate at $b_{\star}(d,k)$ and every legal data set, the pair satisfies Definition 6.1 with these parameters, precision and budget.

The coordinate precision $B$ has no upper restriction in Theorem C. Its time unit is still one word-RAM instruction. The bit count in conclusion 2 concerns storage.
