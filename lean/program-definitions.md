# Definitions of the two word-RAM programs

This is the companion to the [theorem and assumptions](theorem-statement.md). [`NormANN.Target`](NormANN/Spec.lean#L162-L170) quantifies over arbitrary program witnesses. [`Shape.machines`](NormANN/Finish.lean#L11-L15) and [`Shape.standard_width`](NormANN/BitSpace.lean#L104-L114) mention [`Asm.buildProgram`](NormANN/BuildCode.lean#L8) and [`Asm.queryProgram`](NormANN/QueryCode.lean#L9) by name. This appendix expands those two definitions down to their instructions.

| Where to look | Content |
|---|---|
| [Program entry points](#program-entry-points) | The two fixed arrays and their common wrapper |
| [Instruction assembly](#instruction-assembly) | Fixed registers, control flow, expression syntax, memory commands and loops |
| [Startup](#startup) | Parameter calculations, data boundaries and initial locals |
| [Building the forest](#building-the-forest) | Tree loop, jobs, node trials, scans, branching and record writes |
| [Looking up a query](#looking-up-a-query) | Forest search, path traversal and return convention |
| [Distance and oracle arguments](#distance-and-oracle-arguments) | Five signed coefficients, point decoding, quotient, normalization and port |
| [Cut evaluation](#cut-evaluation) | Stored samples, objective, finite differences, retries, updates and parity |

**Reading the excerpts.** Names above the code excerpts are relative to `NormANN.Asm`. For example, `Block.seq` is `NormANN.Asm.Block.seq`. An excerpt inside a namespace can use the final name alone. The links give the path and line range in this directory. The order groups related routines. Some definitions refer forward to later groups. `‹proof›` replaces the evidence that an emitted list has its stated length or that an index fits its finite type. The [word-RAM types and instruction semantics](theorem-statement.md#word-ram-and-norm-port) are shared with the main statement.

The two program definitions reach 216 source declarations under `NormANN.Asm`. Of these, 136 are shared, 60 occur only under Build, and 20 occur only under Query. This count treats structures, inductive types and instances as single source declarations and excludes generated helpers. The global programs have no parameter for the norm, input, random image or machine width. The separate [execution interface](theorem-statement.md#execution-and-charges) supplies these at run time.

## Program entry points

The entry wrapper concatenates startup, the selected body and a read of local slot 15 into physical register 0. `Block.assemble` appends a halt. The role of a program-counter position as a norm port is given by [`isPort`](NormANN/Spec.lean#L58-L59).

### Final wrapper

[`program` · Launch.lean L78–79](NormANN/Launch.lean#L78-L79)

```lean
def program (build : Bool) (body : Block) :=
  (((boot build).seq body).seq ((var 15).code 0)).assemble
```

### Preprocessing

[`buildBody` · BuildCode.lean L7](NormANN/BuildCode.lean#L7) · [`buildProgram` · BuildCode.lean L8](NormANN/BuildCode.lean#L8)

```lean
def buildBody := forestCode.seq (assign 15 (var 5))

def buildProgram := program true buildBody
```

### Query initialization and search

[`queryInit` · QueryCode.lean L7](NormANN/QueryCode.lean#L7) · [`queryBody` · QueryCode.lean L8](NormANN/QueryCode.lean#L8) · [`queryProgram` · QueryCode.lean L9](NormANN/QueryCode.lean#L9)

```lean
def queryInit := (assign 15 0).seq ((assign 16 (var 9)).seq (assign 17 (4*var 1*var 0)))

def queryBody := queryInit.seq lookupLoop

def queryProgram := program false queryBody
```

## Instruction assembly

### Registers and blocks

`Op`, `Inst` and `R` specialize the [operand and instruction definitions](vendor/WordRam/Program.lean#L5-L45) to 16 registers. A block has a length and an emitter taking the starting program counter. Its `size` field requires equality of the emitted length and the declared length at every starting position. The position list covers the emitted block, excluding the appended final halt.

[`Op` · Assembly.lean L5](NormANN/Assembly.lean#L5) · [`Inst` · Assembly.lean L6](NormANN/Assembly.lean#L6) · [`R` · Assembly.lean L7](NormANN/Assembly.lean#L7) · [`Block` · Assembly.lean L56–59](NormANN/Assembly.lean#L56-L59)

```lean
abbrev Op := Operand 16

abbrev Inst := Instr 16

abbrev R := Reg 16

structure Block where
  len : ℕ
  emit : ℕ → List Inst
  size : ∀ i, (emit i).length = len
```

[`Block.empty` · Assembly.lean L63](NormANN/Assembly.lean#L63) · [`Block.op` · Assembly.lean L64](NormANN/Assembly.lean#L64) · [`Block.seq` · Assembly.lean L66–69](NormANN/Assembly.lean#L66-L69) · [`Block.assemble` · Assembly.lean L71–72](NormANN/Assembly.lean#L71-L72)

```lean
def empty : Block := ⟨0,fun _ => [],‹proof›⟩

def op (f : Inst) : Block := ⟨1,fun _ => [f],‹proof›⟩

def seq (a b : Block) : Block where
  len := a.len + b.len
  emit i := a.emit i ++ b.emit (i+a.len)
  size i := ‹proof›

def assemble (a : Block) : Program :=
  ⟨(a.emit 0 ++ [Instr.halt (R := 16)]).toArray,List.range a.len⟩
```

### Tests and branch targets

[`Test` · Control.lean L5–8](NormANN/Control.lean#L5-L8) · [`Test.goto` · Control.lean L11](NormANN/Control.lean#L11) · [`Block.cond` · Control.lean L14–18](NormANN/Control.lean#L14-L18) · [`Block.loop` · Control.lean L20–23](NormANN/Control.lean#L20-L23)

```lean
structure Test where
  cmp : Comparison
  x : Op
  y : Op

def Test.goto (c : Test) (j : ℕ) := Block.op (.branch c.cmp c.x c.y j)

def cond (c : Test) (yes no : Block) : Block where
  len := 1+no.len+1+yes.len
  emit i := (((c.goto (i+1+no.len+1)).seq no).seq
    (op (.jump (i+(1+no.len+1+yes.len))))).emit i ++ yes.emit (i+1+no.len+1)
  size i := ‹proof›

def loop (exit : Test) (body : Block) : Block where
  len := 1+body.len+1
  emit i := (((exit.goto (i+(1+body.len+1))).seq body).seq (op (.jump i))).emit i
  size i := ‹proof›
```

### Expressions and compilation

Local indices are elements of `Fin 256`. Physical register 15 holds their base. A variable reads a local. A computed `get` reads ordinary data below that base and yields zero for a computed address at or above it. Expression operators compile to ordinary word instructions. `mux` selects one of two expressions according to a comparison.

[`Slot` · Expr.lean L5](NormANN/Expr.lean#L5) · [`Bin` · Expr.lean L44–45](NormANN/Expr.lean#L44-L45) · [`Bin.code` · Expr.lean L54–59](NormANN/Expr.lean#L54-L59) · [`Exp` · Expr.lean L72–78](NormANN/Expr.lean#L72-L78)

```lean
abbrev Slot := Fin 256

inductive Bin where
  | add | sub | mul | shr | mod

def Bin.code (b : Bin) (i j : R) : Inst := match b with
  | add => .add i (.reg i) (.reg j)
  | sub => .sub i (.reg i) (.reg j)
  | mul => .mul i (.reg i) (.reg j)
  | shr => .shr i (.reg i) (.reg j)
  | mod => .mod i (.reg i) (.reg j)

inductive Exp where
  | lit (k : ℕ)
  | var (i : Slot)
  | inv (x : Exp)
  | get (x : Exp)
  | op (b : Bin) (x y : Exp)
  | mux (test : Comparison) (x y a b : Exp)
```

[`Exp.instAdd` · Expr.lean L81](NormANN/Expr.lean#L81) · [`Exp.instSub` · Expr.lean L82](NormANN/Expr.lean#L82) · [`Exp.instMul` · Expr.lean L83](NormANN/Expr.lean#L83) · [`Exp.instNeg` · Expr.lean L84](NormANN/Expr.lean#L84)

```lean
instance : Add Exp := ⟨op .add⟩

instance : Sub Exp := ⟨op .sub⟩

instance : Mul Exp := ⟨op .mul⟩

instance : Neg Exp := ⟨fun x => lit 0 - x⟩
```

[`Exp.instMod` · Expr.lean L85](NormANN/Expr.lean#L85) · [`Exp.instOfNat` · Expr.lean L86](NormANN/Expr.lean#L86) · [`Exp.reg` · Expr.lean L110](NormANN/Expr.lean#L110) · [`Exp.code` · Expr.lean L112–122](NormANN/Expr.lean#L112-L122)

```lean
instance : Mod Exp := ⟨op .mod⟩

instance : OfNat Exp n := ⟨lit n⟩

def reg (n : ℕ) : R := ⟨n%16,‹proof›⟩

def code (n : ℕ) : Exp → Block
  | lit k => .op (.mov (reg n) (.imm k))
  | var i => (Block.op (.add (reg n) (.reg 15) (.imm i.val))).seq
    (.op (.load (reg n) (.reg (reg n))))
  | inv x => ((x.code n).seq (.op (.sub (reg n) (.imm 0) (.reg (reg n))))).seq
    (.op (.sub (reg n) (.reg (reg n)) (.imm 1)))
  | get x => (x.code n).seq (.cond ⟨.lt,.reg (reg n),.reg 15⟩
    (.op (.load (reg n) (.reg (reg n)))) (.op (.mov (reg n) (.imm 0))))
  | op b x y => ((x.code n).seq (y.code (n+1))).seq (.op (b.code (reg n) (reg (n+1))))
  | mux cmp x y a b => ((x.code n).seq (y.code (n+1))).seq
    (.cond ⟨cmp,.reg (reg n),.reg (reg (n+1))⟩ (a.code n) (b.code n))
```

### Memory commands and the norm port

`random` emits a random read. The internal `halt` in `call` becomes a charged norm request through [`tick`](NormANN/Spec.lean#L61-L64). `branch` interprets a nonzero word as true.

[`save` · Command.lean L72–73](NormANN/Command.lean#L72-L73) · [`assign` · Command.lean L74](NormANN/Command.lean#L74) · [`random` · Command.lean L75–76](NormANN/Command.lean#L75-L76) · [`call` · Command.lean L77](NormANN/Command.lean#L77)

```lean
def save (i : Slot) :=
  (Block.op (.add 1 (.reg 15) (.imm i.val))).seq (.op (.store (.reg 1) (.reg 0)))

def assign (i : Slot) (x : Exp) := (x.code 0).seq (save i)

def random (i : Slot) (x : Exp) :=
  ((x.code 0).seq (.op (.rload 0 (.reg 0)))).seq (save i)

def call (i : Slot) (x : Exp) := ((x.code 0).seq (.op .halt)).seq (save i)
```

[`write` · Command.lean L78–79](NormANN/Command.lean#L78-L79) · [`zeroTest` · Command.lean L164](NormANN/Command.lean#L164) · [`branch` · Command.lean L165](NormANN/Command.lean#L165)

```lean
def write (x y : Exp) :=
  ((x.code 0).seq (y.code 1)).seq (.op (.store (.reg 0) (.reg 1)))

def zeroTest : Test := ⟨.eq,.reg 0,.imm 0⟩

def branch (x : Exp) (y n : Block) := (x.code 0).seq (.cond zeroTest n y)
```

### Conditional repetition

[`repeatWhile` · While.lean L5–9](NormANN/While.lean#L5-L9)

```lean
def repeatWhile (x : Exp) (b : Block) : Block where
  len := (x.code 0).len+1+b.len+1
  emit i := ((((x.code 0).seq (zeroTest.goto (i+((x.code 0).len+1+b.len+1)))).seq b).seq
      (.op (.jump i))).emit i
  size i := ‹proof›
```

### Counted repetition

[`times` · Counted.lean L6–7](NormANN/Counted.lean#L6-L7)

```lean
def times (j : Slot) (limit : Exp) (body : Block) :=
  (assign j 0).seq (repeatWhile (limit-var j) (body.seq (assign j (var j+1))))
```

### Contiguous writes

These are the definitions for overwriting an array entry per iteration and storing a list of record fields. The numerical update using `overwrite` is in [iteration and projection](#iteration-and-projection).

[`overwrite` · Overwrite.lean L25–26](NormANN/Overwrite.lean#L25-L26)

```lean
def overwrite (counter base : Slot) (limit value : Exp) :=
  times counter limit (write (var base+var counter) value)
```

[`deposit` · Deposit.lean L6–8](NormANN/Deposit.lean#L6-L8)

```lean
def deposit (base : Exp) (offset : ℕ) : List Exp → Block
  | [] => .empty
  | x::xs => (write (base+lit offset) x).seq (deposit base (offset+1) xs)
```

## Startup

### Counting and division

[`countLoop` · Counter.lean L19–21](NormANN/Counter.lean#L19-L21) · [`divLoop` · Counter.lean L63–65](NormANN/Counter.lean#L63-L65)

```lean
def countLoop (r : ℕ) : Block :=
  .loop ⟨.eq,.reg 14,.imm 0⟩
    ((Block.op (.shr 14 (.reg 14) (.imm r))).seq (.op (.add 15 (.reg 15) (.imm 1))))

def divLoop : Block :=
  .loop ⟨.lt,.reg 14,.reg 2⟩
    ((Block.op (.sub 14 (.reg 14) (.reg 2))).seq (.op (.add 15 (.reg 15) (.imm 1))))
```

### Arithmetic commands

[`Calc` · Arithmetic.lean L28–34](NormANN/Arithmetic.lean#L28-L34) · [`Calc.block` · Arithmetic.lean L38–45](NormANN/Arithmetic.lean#L38-L45)

```lean
inductive Calc where
  | add (r : R) (x y : Op)
  | mul (r : R) (x y : Op)
  | sub (r : R) (x y : Op)
  | count (shift init : ℕ)
  | divide
  | pow

def block : Calc → Block
  | add r x y => .op (.add r x y)
  | mul r x y => .op (.mul r x y)
  | sub r x y => .op (.sub r x y)
  | count r a => ((Block.op (.mov 14 (.reg 14))).seq (.op (.mov 15 (.imm a)))).seq (countLoop r)
  | divide => ((Block.op (.mov 14 (.reg 14))).seq (.op (.mov 15 (.imm 0)))).seq divLoop
  | pow => (((Block.op (.sub 14 (.reg 4) (.reg 15))).seq (.op (.sub 15 (.imm 0) (.imm 1)))).seq
    (.op (.shr 15 (.reg 15) (.reg 14)))).seq (.op (.add 15 (.reg 15) (.imm 1)))
```

### Uniform parameter generation

The following instruction plan computes counts and address parameters from the incoming registers. The initial register convention is [`Shape.start`](NormANN/Spec.lean#L108-L116). The parameter formulas are in the [concrete budget section](theorem-statement.md#concrete-choices).

[`Plan.emit` · Generator.lean L8–10](NormANN/Generator.lean#L8-L10) · [`setup` · Generator.lean L30–53](NormANN/Generator.lean#L30-L53) · [`generate` · Generator.lean L140](NormANN/Generator.lean#L140)

```lean
def emit : List Calc → Block
  | [] => .empty
  | c::cs => c.block.seq (emit cs)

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

def generate := Plan.emit setup
```

### Scratch layout and startup

`basePlan` selects the additional space for the Build ID buffers or the Query input. The plan locates the argument buffer after the three numerical work vectors. The locals begin immediately after the buffer. `spill 14` stores the values in registers 0 through 14 in those locals.

[`spill` · Spill.lean L7–10](NormANN/Spill.lean#L7-L10) · [`basePlan` · Spill.lean L61–64](NormANN/Spill.lean#L61-L64) · [`boot` · Spill.lean L66](NormANN/Spill.lean#L66)

```lean
def spill : ℕ → Block
  | 0 => .op (.store (.reg 15) (.reg 0))
  | i+1 => (spill i).seq ((Block.op (.add 0 (.reg 15) (.imm (i+1)))).seq
      (.op (.store (.reg 0) (.reg (reg (i+1))))))

def basePlan (build : Bool) : List Calc :=
  [if build then .mul 14 (.imm 18) (.reg 0) else .mul 14 (.imm 4) (.reg 1),
    .add 14 (.reg 5) (.reg 14), .mul 15 (.imm 3) (.reg 1), .add 14 (.reg 14) (.reg 15),
    .add 15 (.reg 14) (.reg 1)]

def boot (build : Bool) := (generate.seq (Plan.emit (basePlan build))).seq (spill 14)
```

## Building the forest

### Forest loop

[`treeBody` · BuildForest.lean L60](NormANN/BuildForest.lean#L60) · [`forestCode` · BuildForest.lean L62](NormANN/BuildForest.lean#L62)

```lean
def treeBody := treeStart.seq buildLoop

def forestCode := times 16 (var 9) treeBody
```

### First job of a tree

The initial ID sequence is $0,\ldots,n-1$. The first five job fields are the source address, destination address, size, random address and continuation. The zero continuation ends the tree.

[`firstIds` · TreeStart.lean L48](NormANN/TreeStart.lean#L48) · [`setRoot` · TreeStart.lean L49](NormANN/TreeStart.lean#L49) · [`initialFields` · TreeStart.lean L50](NormANN/TreeStart.lean#L50) · [`treeStart` · TreeStart.lean L51](NormANN/TreeStart.lean#L51)

```lean
def firstIds := overwrite 18 5 (var 0) (var 18)

def setRoot := assign 17 (4*var 1*var 0 + var 12*var 16)

def initialFields := [var 5,var 5+var 0,var 0,var 8*(var 10*(1+var 11))*var 16,0]

def treeStart := firstIds.seq (setRoot.seq (depositHere initialFields))
```

### Job dispatch

The head pointer is slot 17. The size is read into slot 22. The large-job branch runs when the size exceeds one. An accepted node pushes child records. Failure uses the terminal failure record.

[`large` · Traversal.lean L7](NormANN/Traversal.lean#L7) · [`expandJob` · Traversal.lean L8](NormANN/Traversal.lean#L8) · [`buildStep` · Traversal.lean L9](NormANN/Traversal.lean#L9) · [`buildLoop` · Traversal.lean L10](NormANN/Traversal.lean#L10)

```lean
def large := mux .lt 1 (var 22) 1 0

def expandJob := nodeCode.seq (branch (var 32) putFork failJob)

def buildStep := openJob.seq (branch large expandJob terminal)

def buildLoop := repeatWhile (var 17) buildStep
```

### Pending records and terminals

[`openJob` · Job.lean L14](NormANN/Job.lean#L14) · [`depositHere` · Job.lean L44](NormANN/Job.lean#L44) · [`takeLink` · Job.lean L45](NormANN/Job.lean#L45)

```lean
def openJob := five 20 (fun i => get (var 17+lit i.val))

def depositHere (xs : List Exp) := deposit (var 17) 0 xs

def takeLink := assign 17 (var 24)
```

[`failJob` · Job.lean L46](NormANN/Job.lean#L46) · [`leafJob` · Job.lean L47](NormANN/Job.lean#L47) · [`terminal` · Job.lean L48](NormANN/Job.lean#L48)

```lean
def failJob := (write (var 17) 0).seq takeLink

def leafJob := (write (var 17) 1).seq ((write (var 17+1) (get (var 20))).seq takeLink)

def terminal := branch (var 22) leafJob failJob
```

### Candidate loop

[`nodeGuard` · NodeCode.lean L7](NormANN/NodeCode.lean#L7) · [`nextDraw` · NodeCode.lean L8](NormANN/NodeCode.lean#L8) · [`nodeLoop` · NodeCode.lean L9](NormANN/NodeCode.lean#L9) · [`nodeInit` · NodeCode.lean L10](NormANN/NodeCode.lean#L10) · [`nodeCode` · NodeCode.lean L11](NormANN/NodeCode.lean#L11)

```lean
def nodeGuard := mux .eq (var 32) 0 (var 31) 0

def nextDraw := (assign 30 (var 30+(1+var 11))).seq (assign 31 (var 31-1))

def nodeLoop := repeatWhile nodeGuard (drawCode.seq nextDraw)

def nodeInit := (assign 30 (var 23)).seq ((assign 31 (var 10)).seq (assign 32 0))

def nodeCode := mask.seq (nodeInit.seq nodeLoop)
```

### Selector mask

[`shiftCounter` · Mask.lean L6](NormANN/Mask.lean#L6) · [`maskLoop` · Mask.lean L7](NormANN/Mask.lean#L7) · [`mask` · Mask.lean L8](NormANN/Mask.lean#L8)

```lean
def shiftCounter := (assign 25 (var 25*2)).seq (assign 26 (op .shr (var 26) 1))

def maskLoop := repeatWhile (var 26) shiftCounter

def mask := ((assign 25 1).seq (assign 26 (var 22-1))).seq maskLoop
```

### Reading a candidate and copying a sample

The selector is reduced modulo a power of two, followed by an explicit range check. An out-of-range value sets the result tag to zero.

[`readDraw` · DrawCode.lean L7](NormANN/DrawCode.lean#L7) · [`inRange` · DrawCode.lean L8](NormANN/DrawCode.lean#L8) · [`selectInit` · DrawCode.lean L9](NormANN/DrawCode.lean#L9) · [`selectCode` · DrawCode.lean L10](NormANN/DrawCode.lean#L10) · [`drawCode` · DrawCode.lean L11](NormANN/DrawCode.lean#L11)

```lean
def readDraw := (random 40 (var 30)).seq (assign 41 (var 40 % var 25))

def inRange := mux .lt (var 41) (var 22) 1 0

def selectInit := (assign 33 (get (var 20+var 41))).seq ((assign 55 (var 30+1)).seq (assign 56 (var 17+3)))

def selectCode := selectInit.seq (copySeed.seq decideRule)

def drawCode := readDraw.seq (branch inRange selectCode (assign 32 0))
```

[`copyBody` · Copy.lean L6](NormANN/Copy.lean#L6) · [`copySeed` · Copy.lean L7](NormANN/Copy.lean#L7)

```lean
def copyBody := (random 58 (var 55 + var 57)).seq (write (var 56+var 57) (var 58))

def copySeed := times 57 (var 11) copyBody
```

### Row filtering

[`emitId` · Scatter.lean L7](NormANN/Scatter.lean#L7) · [`scanNext` · Scatter.lean L8](NormANN/Scatter.lean#L8) · [`scatterBody` · Scatter.lean L9–10](NormANN/Scatter.lean#L9-L10)

```lean
def emitId := (write (var 44) (get (var 45))).seq (assign 44 (var 44+1))

def scanNext := (assign 45 (var 45+1)).seq (assign 46 (var 46-1))

def scatterBody (judge : Block) (test : Exp) :=
  judge.seq ((branch test emitId .empty).seq scanNext)
```

[`scatterLoop` · Scatter.lean L11](NormANN/Scatter.lean#L11) · [`scatterInit` · Scatter.lean L12–13](NormANN/Scatter.lean#L12-L13) · [`scatter` · Scatter.lean L14](NormANN/Scatter.lean#L14)

```lean
def scatterLoop (judge : Block) (test : Exp) := repeatWhile (var 46) (scatterBody judge test)

def scatterInit (dst : Exp) :=
  (assign 44 dst).seq ((assign 45 (var 20)).seq (assign 46 (var 22)))

def scatter (dst : Exp) (judge : Block) (test : Exp) := (scatterInit dst).seq (scatterLoop judge test)
```

### Center and cut tests on individual IDs

[`prepJudge` · Judge.lean L8–9](NormANN/Judge.lean#L8-L9) · [`judgeCode` · Judge.lean L10](NormANN/Judge.lean#L10) · [`want` · Judge.lean L11](NormANN/Judge.lean#L11)

```lean
def prepJudge := (assign 60 (4*var 1*get (var 45))).seq ((assign 61 (4*var 1*var 33)).seq
  ((assign 62 (var 17+3)).seq (assign 63 3)))

def judgeCode (cut : Bool) := prepJudge.seq (if cut then paint else check)

def want (side : Bool) := if side then var 64 else mux .eq (var 64) 0 1 0
```

### Child intervals

[`partitionIds` · Split.lean L8–9](NormANN/Split.lean#L8-L9) · [`scanLeft` · Split.lean L11–12](NormANN/Split.lean#L11-L12) · [`scanRight` · Split.lean L13–14](NormANN/Split.lean#L13-L14)

```lean
def partitionIds (dst : Exp) (cut side : Bool) :=
  scatter dst (judgeCode cut) (want side)

def scanLeft (cut : Bool) := (partitionIds (var 21) cut false).seq
  (assign 34 (var 44-var 21))

def scanRight := (partitionIds (var 21+var 34) true true).seq
  (assign 35 (var 44-(var 21+var 34)))
```

### Acceptance and priority

Tags 0, 1, 2 and 3 stand for failure, leaf, center and cut. The heavy test compares twice the number remaining with the original size. A center has priority. The balance test compares each child count times 4096 with the parent count times 4095. The tests include equality.

[`heavy` · Decide.lean L8](NormANN/Decide.lean#L8) · [`balanced` · Decide.lean L9–10](NormANN/Decide.lean#L9-L10) · [`acceptCenter` · Decide.lean L11](NormANN/Decide.lean#L11) · [`tryCut` · Decide.lean L12](NormANN/Decide.lean#L12) · [`decideRule` · Decide.lean L13](NormANN/Decide.lean#L13)

```lean
def heavy := mux .le (2*var 34) (var 22) 1 0

def balanced := mux .le (4096*var 34) (4095*var 22)
  (mux .le (4096*var 35) (4095*var 22) 3 0) 0

def acceptCenter := (assign 35 0).seq (assign 32 2)

def tryCut := (scanLeft true).seq (scanRight.seq (assign 32 balanced))

def decideRule := (scanLeft false).seq (branch heavy acceptCenter tryCut)
```

### Fork header and child jobs

The left record follows the parent stride. The right address accounts for the full left allocation, including an empty left job. Slots 20 and 21 exchange source and destination roles. Both child jobs use `childRand`.

[`childRand` · ForkCode.lean L8](NormANN/ForkCode.lean#L8) · [`sizeExp` · ForkCode.lean L9](NormANN/ForkCode.lean#L9) · [`leftExp` · ForkCode.lean L10](NormANN/ForkCode.lean#L10) · [`rightExp` · ForkCode.lean L11](NormANN/ForkCode.lean#L11)

```lean
def childRand := var 23 + var 10*(1+var 11)

def sizeExp := mux .eq (var 34) 0 1 (4*var 34 - 1)

def leftExp := var 17 + (3+var 11)

def rightExp := leftExp + (3+var 11)*sizeExp
```

[`parentFields` · ForkCode.lean L12](NormANN/ForkCode.lean#L12) · [`leftFields` · ForkCode.lean L13](NormANN/ForkCode.lean#L13) · [`rightFields` · ForkCode.lean L14](NormANN/ForkCode.lean#L14) · [`putFork` · ForkCode.lean L15–16](NormANN/ForkCode.lean#L15-L16)

```lean
def parentFields := [var 32,var 33,rightExp]

def leftFields := [var 21,var 20,var 34,childRand,rightExp]

def rightFields := [var 21+var 34,var 20+var 34,var 35,childRand,var 24]

def putFork := (depositHere parentFields).seq ((deposit leftExp 0 leftFields).seq
  ((deposit rightExp 0 rightFields).seq (assign 17 leftExp)))
```

## Looking up a query

### Forest cursor

The loop stops on a nonzero result or after the last tree.

[`seekInit` · QForest.lean L7](NormANN/QForest.lean#L7) · [`seekNext` · QForest.lean L8](NormANN/QForest.lean#L8) · [`seek` · QForest.lean L9](NormANN/QForest.lean#L9) · [`seekGuard` · QForest.lean L10](NormANN/QForest.lean#L10) · [`lookupLoop` · QForest.lean L11](NormANN/QForest.lean#L11)

```lean
def seekInit := (assign 20 0).seq (assign 21 (var 17))

def seekNext := (assign 15 (var 20)).seq ((assign 17 (var 17+var 12)).seq (assign 16 (var 16-1)))

def seek := seekInit.seq (path.seq seekNext)

def seekGuard := mux .eq (var 15) 0 (var 16) 0

def lookupLoop := repeatWhile seekGuard seek
```

### Reading the current record

[`tag` · QueryEnv.lean L58](NormANN/QueryEnv.lean#L58) · [`refId` · QueryEnv.lean L59](NormANN/QueryEnv.lean#L59) · [`leftChild` · QueryEnv.lean L60](NormANN/QueryEnv.lean#L60) · [`prepNode` · QueryEnv.lean L61–62](NormANN/QueryEnv.lean#L61-L62)

```lean
def tag := get (var 21)

def refId := get (var 21+1)

def leftChild := var 21 + (3+var 11)

def prepNode := (assign 60 (var 5)).seq ((assign 61 (4*var 1*refId)).seq
  ((assign 62 (var 21+3)).seq (assign 63 5)))
```

### Branches along one path

Tag zero terminates the path. On a leaf or center the distance check sets slot 64. On a cut `paint` sets it. The selected result is zero or the stored ID plus one. A rejected center continues to the left child. A cut uses the left child or the stored right address.

[`pickId` · QBranch.lean L8](NormANN/QBranch.lean#L8) · [`resume` · QBranch.lean L9](NormANN/QBranch.lean#L9) · [`descend` · QBranch.lean L10](NormANN/QBranch.lean#L10) · [`nearStep` · QBranch.lean L11](NormANN/QBranch.lean#L11)

```lean
def pickId := mux .eq (var 64) 0 0 (refId+1)

def resume := mux .eq (var 64) 0 (mux .eq tag 1 0 leftChild) 0

def descend := mux .eq (var 64) 0 leftChild (get (var 21 + 2))

def nearStep := check.seq ((assign 20 pickId).seq (assign 21 resume))
```

[`cutStep` · QBranch.lean L12](NormANN/QBranch.lean#L12) · [`isCut` · QBranch.lean L13](NormANN/QBranch.lean#L13) · [`hop` · QBranch.lean L14](NormANN/QBranch.lean#L14) · [`path` · QBranch.lean L15](NormANN/QBranch.lean#L15)

```lean
def cutStep := paint.seq (assign 21 descend)

def isCut := mux .eq tag 3 1 0

def hop := branch tag (prepNode.seq (branch isCut cutStep nearStep)) (assign 21 0)

def path := repeatWhile (var 21) hop
```

## Distance and oracle arguments

### Signed arithmetic and five coefficients

`Five` is a vector of five expressions. The definitions below implement word powers of two, a signed test, sign extension on shifts, carries, selection and absolute value.

[`Five` · Circuit.lean L40](NormANN/Circuit.lean#L40) · [`Exp.pow` · Circuit.lean L61](NormANN/Circuit.lean#L61) · [`Exp.factor` · Circuit.lean L62](NormANN/Circuit.lean#L62) · [`Exp.nonneg` · Circuit.lean L63](NormANN/Circuit.lean#L63)

```lean
abbrev Five := Fin 5 → Exp

def pow (width n : Exp) := op .shr (0-1) (width-n) + 1

def factor (width u : Exp) (p : ℕ) := pow width (lit p * u)

def nonneg (width x a b : Exp) := mux .lt x (pow width (width-1)) a b
```

[`Exp.flip` · Circuit.lean L64](NormANN/Circuit.lean#L64) · [`Exp.ash` · Circuit.lean L65](NormANN/Circuit.lean#L65) · [`Exp.carry` · Circuit.lean L66](NormANN/Circuit.lean#L66) · [`Exp.sign` · Circuit.lean L67–69](NormANN/Circuit.lean#L67-L69)

```lean
def flip (x : Exp) := inv x

def ash (width x k : Exp) := nonneg width x (op .shr x k) (flip (op .shr (flip x) k))

def carry (width x y : Exp) := ash width x (op .shr width 1) + y

def sign (width : Exp) (x : Five) (a b : Exp) : Exp :=
  let c := carry width
  nonneg width (c (c (c (c (x 0) (x 1)) (x 2)) (x 3)) (x 4)) a b
```

[`Exp.scale` · Circuit.lean L85](NormANN/Circuit.lean#L85) · [`Exp.choose5` · Circuit.lean L86](NormANN/Circuit.lean#L86) · [`Exp.abs5` · Circuit.lean L87](NormANN/Circuit.lean#L87)

```lean
def scale (a : Exp) (x : Five) : Five := fun i => a*x i

def choose5 (width : Exp) (z a b : Five) : Five := fun i => sign width z (a i) (b i)

def abs5 (width : Exp) (x : Five) : Five := choose5 width x x (-x)
```

### Decoding and local banks

[`Exp.split5` · Coordinates.lean L6–10](NormANN/Coordinates.lean#L6-L10) · [`Exp.coef` · Coordinates.lean L12](NormANN/Coordinates.lean#L12) · [`Exp.point` · Coordinates.lean L13–16](NormANN/Coordinates.lean#L13-L16) · [`Exp.start5` · Coordinates.lean L18–19](NormANN/Coordinates.lean#L18-L19)

```lean
def split5 (width a b c : Exp) : Five :=
  let k := op .shr width 1
  let r := pow width k
  let e := pow width (width%2)
  ![a%r,op .shr a k,e*(b%r),e*op .shr b k,e*e*c]

def coef (addr i : Exp) (j : Fin 4) := get (addr+4*i+lit j.val)

def point (width addr i : Exp) : Five :=
  let a := coef addr i
  let x := split5 width (a 1) (a 2) (a 3)
  fun j => mux .eq (a 0) 0 (x j) (-x j)

def start5 (width B R : Exp) :=
  scale R (split5 width (pow width B) (mux .eq B width 1 0) 0)
```

[`slot` · Coordinates.lean L51](NormANN/Coordinates.lean#L51) · [`bank` · Coordinates.lean L52](NormANN/Coordinates.lean#L52) · [`five` · Coordinates.lean L53–55](NormANN/Coordinates.lean#L53-L55)

```lean
def slot (k : ℕ) (i : Fin 5) : Slot := ⟨(k+i.val)%256,‹proof›⟩

def bank (k : ℕ) : Five := fun i => var (slot k i)

def five (k : ℕ) (x : Five) :=
  (assign (slot k 0) (x 0)).seq ((assign (slot k 1) (x 1)).seq
    ((assign (slot k 2) (x 2)).seq ((assign (slot k 3) (x 3)).seq (assign (slot k 4) (x 4)))))
```

### Scanning a tuple

[`origin` · Scan.lean L7](NormANN/Scan.lean#L7) · [`diff` · Scan.lean L8](NormANN/Scan.lean#L8) · [`candidate` · Scan.lean L26](NormANN/Scan.lean#L26)

```lean
def origin := start5 (var 4) (var 3) (var 13)

def diff (i : Exp) : Five := point (var 4) (var 60) i - point (var 4) (var 61) i

def candidate := abs5 (var 4) (diff (var 219))
```

[`retainOld` · Scan.lean L27](NormANN/Scan.lean#L27) · [`scanStep` · Scan.lean L28](NormANN/Scan.lean#L28) · [`runScan` · Scan.lean L29](NormANN/Scan.lean#L29)

```lean
def retainOld := sign (var 4) (bank 220 - candidate) 1 0

def scanStep := branch retainOld .empty (five 220 candidate)

def runScan := (five 220 origin).seq (times 219 (var 1) scanStep)
```

### Signed quotient

The bisection starts at $-2^b$, with initial step $2^{b+1}$ and $b+2$ iterations, where $b=32u$ and local slot 7 holds $u$. The arithmetic expressions use word operations.

[`mid` · Divide.lean L12](NormANN/Divide.lean#L12) · [`nextLow` · Divide.lean L13](NormANN/Divide.lean#L13) · [`quotientBody` · Divide.lean L14–16](NormANN/Divide.lean#L14-L16) · [`quotientLoop` · Divide.lean L17](NormANN/Divide.lean#L17)

```lean
def mid : Exp := var 240 + var 241

def nextLow (a b : Five) := sign (var 4) (a - scale mid b) mid (var 240)

def quotientBody (a b : Five) :=
  (assign 240 (nextLow a b)).seq ((assign 241 (op .shr (var 241) 1)).seq
    (assign 242 (var 242 - 1)))

def quotientLoop (a b : Five) := repeatWhile (var 242) (quotientBody a b)
```

[`zExp` · Divide.lean L19](NormANN/Divide.lean#L19) · [`qInit` · Divide.lean L20–21](NormANN/Divide.lean#L20-L21) · [`divide` · Divide.lean L22](NormANN/Divide.lean#L22)

```lean
def zExp := factor (var 4) (var 7) 32

def qInit := (assign 240 (-zExp)).seq
  ((assign 241 (zExp+zExp)).seq (assign 242 (32*var 7+2)))

def divide (a b : Five) := qInit.seq (quotientLoop a b)
```

### Filling and calling the port

[`bufferBody` · Buffer.lean L75–76](NormANN/Buffer.lean#L75-L76) · [`bufCall` · Buffer.lean L77–78](NormANN/Buffer.lean#L77-L78)

```lean
def bufferBody (a b : Five) :=
  (divide a b).seq (write (var 14 + var 230) (var 240))

def bufCall (a b : Five) :=
  (times 230 (var 1) (bufferBody a b)).seq (call 229 (var 14))
```

### Distance threshold and normalization

For the distance comparison, slot 63 holds the multiplier. The [construction test](NormANN/Judge.lean#L8-L11) sets it to three. The query path in [`Asm.prepNode`](NormANN/QueryEnv.lean#L61-L62) uses five. Both paths use the same distance and normalization definitions.

[`gridNumerator` · DistanceCode.lean L72](NormANN/DistanceCode.lean#L72) · [`measure` · DistanceCode.lean L73](NormANN/DistanceCode.lean#L73) · [`measurement` · DistanceCode.lean L74](NormANN/DistanceCode.lean#L74) · [`baseline` · DistanceCode.lean L75](NormANN/DistanceCode.lean#L75)

```lean
def gridNumerator := scale zExp (diff (var 230))

def measure := runScan.seq (bufCall gridNumerator (bank 220))

def measurement := scale (var 229 + var 1 + 1) (bank 220)

def baseline := scale zExp origin
```

[`checkExp` · DistanceCode.lean L115](NormANN/DistanceCode.lean#L115) · [`check` · DistanceCode.lean L116](NormANN/DistanceCode.lean#L116) · [`normal5` · DistanceCode.lean L117](NormANN/DistanceCode.lean#L117) · [`normalization` · DistanceCode.lean L118](NormANN/DistanceCode.lean#L118)

```lean
def checkExp := sign (var 4) (scale (var 63) baseline - measurement) 1 0

def check := measure.seq (assign 64 checkExp)

def normal5 := choose5 (var 4) (baseline-measurement) baseline measurement

def normalization := measure.seq (five 65 normal5)
```

## Cut evaluation

### Entry and vector addresses

[`prepare` · PaintCode.lean L7–8](NormANN/PaintCode.lean#L7-L8) · [`paint` · PaintCode.lean L9](NormANN/PaintCode.lean#L9)

```lean
def prepare := (assign 71 (var 14 - 3*var 1)).seq
  ((assign 72 (var 71+var 1)).seq (assign 73 (var 72+var 1)))

def paint := normalization.seq (prepare.seq parity)
```

### Product of signs across scales

The evaluator tracks the product obtained from the computed coordinates and a separate product for zero coordinates. The final expression selects the latter on abort.

[`parityInit` · ParityCode.lean L7](NormANN/ParityCode.lean#L7) · [`accumulate` · ParityCode.lean L8](NormANN/ParityCode.lean#L8) · [`lastBit` · ParityCode.lean L9](NormANN/ParityCode.lean#L9) · [`parity` · ParityCode.lean L10](NormANN/ParityCode.lean#L10)

```lean
def parityInit := (assign 74 1).seq ((assign 75 1).seq (assign 76 1))

def accumulate := parityInit.seq (times 70 (var 6) oneLevel)

def lastBit := nonneg (var 4) (mux .eq (var 76) 0 (var 75) (var 74)) 1 0

def parity := accumulate.seq (assign 64 lastBit)
```

### One scale and its stored sample

[`mergeSigns` · OneLevel.lean L7–8](NormANN/OneLevel.lean#L7-L8) · [`oneLevel` · OneLevel.lean L9](NormANN/OneLevel.lean#L9)

```lean
def mergeSigns := (assign 74 (var 74*var 100)).seq
  ((assign 75 (var 75*var 101)).seq (assign 76 (mux .eq (var 92) 0 0 (var 76))))

def oneLevel := selectTape.seq (scaleCode.seq (marks.seq mergeSigns))
```

[`spanExp` · SeedCode.lean L31](NormANN/SeedCode.lean#L31) · [`selectTape` · SeedCode.lean L32–33](NormANN/SeedCode.lean#L32-L33)

```lean
def spanExp := (var 1 * (20*var 7)) * fac 14

def selectTape := (assign 80 (var 62 + spanExp * var 70)).seq
  (assign 77 (var 62 + var 6 * spanExp + var 1 * var 70))
```

### Initialization and bounded iteration

[`clear` · ScaleCode.lean L7](NormANN/ScaleCode.lean#L7) · [`loopInit` · ScaleCode.lean L8](NormANN/ScaleCode.lean#L8) · [`scaleCode` · ScaleCode.lean L9](NormANN/ScaleCode.lean#L9)

```lean
def clear := (overwrite 100 72 (var 1) 0).seq (overwrite 100 71 (var 1) 0)

def loopInit := (assign 90 (var 80)).seq ((assign 91 (fac 14)).seq (assign 92 1))

def scaleCode := clear.seq (loopInit.seq iterations)
```

[`iterGuard` · Iterations.lean L11](NormANN/Iterations.lean#L11) · [`bumpBlock` · Iterations.lean L12](NormANN/Iterations.lean#L12) · [`iterations` · Iterations.lean L13](NormANN/Iterations.lean#L13)

```lean
def iterGuard := mux .eq (var 92) 0 0 (var 91)

def bumpBlock := (assign 90 (var 90 + var 1*(20*var 7))).seq (assign 91 (var 91-1))

def iterations := repeatWhile iterGuard (advanceCode.seq bumpBlock)
```

[`advanceCode` · Advance.lean L6](NormANN/Advance.lean#L6)

```lean
def advanceCode := retryCode.seq (branch (var 121) applyStep (assign 92 0))
```

### Attempts and retries

[`retryGuard` · Retry.lean L7](NormANN/Retry.lean#L7) · [`bumpDraw` · Retry.lean L8](NormANN/Retry.lean#L8) · [`retries` · Retry.lean L9](NormANN/Retry.lean#L9) · [`retryInit` · Retry.lean L10](NormANN/Retry.lean#L10) · [`retryCode` · Retry.lean L11](NormANN/Retry.lean#L11)

```lean
def retryGuard := mux .eq (var 121) 0 (var 111) 0

def bumpDraw := (assign 110 (var 110 + var 1)).seq (assign 111 (var 111 - 1))

def retries := repeatWhile retryGuard (attemptCode.seq bumpDraw)

def retryInit := (assign 110 (var 90)).seq ((assign 111 (20*var 7)).seq (assign 121 0))

def retryCode := retryInit.seq retries
```

[`center` · AttemptCode.lean L6–7](NormANN/AttemptCode.lean#L6-L7) · [`attemptCode` · AttemptCode.lean L8](NormANN/AttemptCode.lean#L8)

```lean
def center := (assign 151 0).seq (evaluateAt.seq
  ((assign 122 (var 160)).seq (assign 121 1)))

def attemptCode := center.seq (times 120 (var 1) axis)
```

### Per-axis stencil

[`neighbor` · Axis.lean L7–8](NormANN/Axis.lean#L7-L8) · [`both` · Axis.lean L9](NormANN/Axis.lean#L9) · [`gapExp` · Axis.lean L10](NormANN/Axis.lean#L10) · [`axis` · Axis.lean L11](NormANN/Axis.lean#L11)

```lean
def neighbor (a : Exp) :=
  (assign 150 (var 120)).seq ((assign 151 a).seq evaluateAt)

def both := (neighbor 16).seq ((assign 123 (var 160)).seq (neighbor (-16)))

def gapExp := nonneg (var 4) (12 - ((var 123-var 122) - (var 122-var 160))) (var 121) 0

def axis := both.seq ((assign 121 gapExp).seq (write (var 73+var 120) (var 123-var 122)))
```

### Objective and oracle reply

[`fac` · ObjectiveCode.lean L7](NormANN/ObjectiveCode.lean#L7) · [`drawWord` · ObjectiveCode.lean L8](NormANN/ObjectiveCode.lean#L8) · [`shifted` · ObjectiveCode.lean L9](NormANN/ObjectiveCode.lean#L9) · [`sample` · ObjectiveCode.lean L10](NormANN/ObjectiveCode.lean#L10)

```lean
def fac (p : ℕ) := factor (var 4) (var 7) p

def drawWord := get (var 110 + var 230) % fac 10

def shifted := get (var 71 + var 230) * fac 4 + 16*(drawWord + 1)

def sample := shifted + mux .eq (var 230) (var 150) (var 151) 0
```

[`offset` · ObjectiveCode.lean L11](NormANN/ObjectiveCode.lean#L11) · [`numerator` · ObjectiveCode.lean L12–13](NormANN/ObjectiveCode.lean#L12-L13) · [`divisor` · ObjectiveCode.lean L14](NormANN/ObjectiveCode.lean#L14) · [`sqExp` · ObjectiveCode.lean L15](NormANN/ObjectiveCode.lean#L15)

```lean
def offset := 16*fac 19

def numerator := scale (fac 31) (scale offset (scale (fac 32) (diff (var 230))) -
  scale (sample * pow (var 4) (var 70)) (bank 65))

def divisor := scale offset (bank 65)

def sqExp := var 200 + sample * sample
```

[`squares` · ObjectiveCode.lean L16](NormANN/ObjectiveCode.lean#L16) · [`reply` · ObjectiveCode.lean L17](NormANN/ObjectiveCode.lean#L17) · [`evaluateAt` · ObjectiveCode.lean L18](NormANN/ObjectiveCode.lean#L18)

```lean
def squares := (assign 200 0).seq (times 230 (var 1) (assign 200 sqExp))

def reply := ash (var 4) (512 * fac 7 * var 229 + var 200 + 16*fac 12) (12*var 7+5)

def evaluateAt := squares.seq ((bufCall numerator divisor).seq (assign 160 reply))
```

### Iteration and projection

[`accExp` · Overwrite.lean L61](NormANN/Overwrite.lean#L61) · [`clip` · Overwrite.lean L62](NormANN/Overwrite.lean#L62) · [`projectExp` · Overwrite.lean L67](NormANN/Overwrite.lean#L67) · [`applyStep` · Overwrite.lean L68](NormANN/Overwrite.lean#L68)

```lean
def accExp := get (var 72+var 100) + get (var 71+var 100)

def clip (width b x : Exp) := nonneg width (x-b) b (nonneg width (x+b) x (-b))

def projectExp := clip (var 4) (32*fac 15) (get (var 71+var 100) - get (var 73+var 100))

def applyStep := (overwrite 100 72 (var 1) accExp).seq (overwrite 100 71 (var 1) projectExp)
```

### Midpoint comparisons and signs

[`markExp` · Marks.lean L7–13](NormANN/Marks.lean#L7-L13) · [`threshold` · Marks.lean L15](NormANN/Marks.lean#L15) · [`average` · Marks.lean L16](NormANN/Marks.lean#L16) · [`marked` · Marks.lean L17](NormANN/Marks.lean#L17)

```lean
def markExp (x j : Exp) :=
  let q := 16*fac 29
  let square := q*q
  let a := 8*square
  let lhs := fac 4 * (x * nonneg (var 4) x x (-x) + a) + a
  let rhs := (j+1) * (16*square)
  nonneg (var 4) (lhs-rhs) (-1) 1

def threshold := get (var 77 + var 99) % fac 4

def average := mux .eq (var 92) 0 0 (get (var 72 + var 99))

def marked := var 100 * markExp average threshold
```

[`forZero` · Marks.lean L18](NormANN/Marks.lean#L18) · [`markStep` · Marks.lean L19](NormANN/Marks.lean#L19) · [`markInit` · Marks.lean L20](NormANN/Marks.lean#L20) · [`marks` · Marks.lean L21](NormANN/Marks.lean#L21)

```lean
def forZero := var 101 * markExp 0 threshold

def markStep := (assign 100 marked).seq (assign 101 forZero)

def markInit := (assign 100 1).seq (assign 101 1)

def marks := markInit.seq (times 99 (var 1) markStep)
```

[Return to the main statement and its assumptions](theorem-statement.md#main-statement).
