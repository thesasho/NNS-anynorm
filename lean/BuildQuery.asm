# Approximate near-neighbor search in general norms
# =================================================
#
# Two independent word-RAM programs compiled from NormANN/Source/BuildQuery.lean.
# Build has 6,340 instructions and Query has 5,015. Each starts at PC 0 and
# includes its own copy of the shared routines at PCs 3 through 4628.
#
# Reading the listing
#   PC is an absolute instruction address within the current program.
#   L refers to a line of BuildQuery.ramlang. Each source comment precedes
#   the instructions for that statement. A conditional branches to the true
#   arm, so the false arm appears first in the assembly.
#   Removing blank lines and full-line comments from each section recovers
#   the compiler exports Build.asm and Query.asm, including inline comments.
#
# Machine
#   r0 through r15 hold w-bit words. Arithmetic wraps modulo 2^w. The first
#   operand of a register operation is its destination. shr shifts in zeros.
#   load and store use word addresses in brackets. rload reads the separate
#   random image. Only Build uses it.
#   beq, bne, blt and ble compare two unsigned words using ==, !=, < and
#   <= respectively. If the test passes, jump to the last operand.
#   jmp takes a PC and jmpr takes a register. call r3, t saves the next PC
#   in r3 and jumps to t. halt stops the program.
#   norm at PC 76 reads d signed words starting at the address in r0 and
#   replaces r0 with the signed oracle reply. Execution resumes at PC 77.
#
# Entry and calls
#   At PC 0, r0 through r5 hold n, d, k, B, w and the retained length.
#   The remaining registers start at zero. The first jump goes to the
#   entry adapter at the end of the program.
#   During a call, r0 points to the next free stack word, r1 to the frame
#   base and r2 to the exclusive stack limit. The link is in r3 and the
#   result in r4. The adapter moves the final result to r0.
#   Frame slots 0 and 1 save the caller's frame pointer and return PC.
#   Arguments start at slot 2, followed by locals and temporaries.
#   A failed stack check branches to PC 1 and halts with r5 set to 2.

# BUILD  |  6,340 instructions  |  PCs 0 through 6339
# ===================================================
# Start with r5 = 0 and the n encoded points at address 0.
# The adapter at PC 6234 computes the layout and calls build at PC 6166.
# Keep the first K words of memory, where K is the value returned in r0.

jmp 6234  # PC 0  Build entry. r0..r5 = n, d, k, B, w, kept
mov r5, 2  # PC 1  Stack exhaustion
halt

# Shared routines
# ---------------

# carry  |  BuildQuery.ramlang L38
add r8, r1, 1  # PC 3  fn carry(x, y, width)  frame 14
store [r8], r3
# PC 5  L39   let k = width >> 1;
add r8, r1, 4
load r6, [r8]
mov r7, 1
shr r6, r6, r7
add r8, r1, 5
store [r8], r6
# PC 11  L40   let bias = ((0 - 1) >> 1) + 1;
mov r6, 0
mov r7, 1
sub r6, r6, r7
add r8, r1, 8
store [r8], r6
add r8, r1, 8
load r6, [r8]
mov r7, 1
shr r6, r6, r7
add r8, r1, 7
store [r8], r6
add r8, r1, 7
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 6
store [r8], r6
# PC 28  L41   return ((x + bias) >> k) - (bias >> k) + y;
add r8, r1, 2
load r6, [r8]
add r8, r1, 6
load r7, [r8]
add r6, r6, r7
add r8, r1, 12
store [r8], r6
add r8, r1, 12
load r6, [r8]
add r8, r1, 5
load r7, [r8]
shr r6, r6, r7
add r8, r1, 11
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r1, 5
load r7, [r8]
shr r6, r6, r7
add r8, r1, 13
store [r8], r6
add r8, r1, 11
load r6, [r8]
add r8, r1, 13
load r7, [r8]
sub r6, r6, r7
add r8, r1, 10
store [r8], r6
add r8, r1, 10
load r6, [r8]
add r8, r1, 3
load r7, [r8]
add r6, r6, r7
add r8, r1, 9
store [r8], r6
add r8, r1, 9
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# norm  |  BuildQuery.ramlang L47
add r8, r1, 1  # PC 71  fn norm(buffer)  frame 3
store [r8], r3
# PC 73  Save the stack pointer before using r0 for the buffer address.
mov r10, r0
add r8, r1, 2
load r0, [r8]
norm  # PC 76  Signed norm port. r0 = vector address on entry, signed reply on return
# PC 77  Move the reply to the result register and restore the stack pointer.
mov r4, r0
mov r0, r10
# PC 79  Restore the link and release the three-word frame.
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# count_digits  |  BuildQuery.ramlang L51
add r8, r1, 1  # PC 85  fn count_digits(x, shift)  frame 5
store [r8], r3
# PC 87  L52   let count = 0;
mov r6, 0
add r8, r1, 4
store [r8], r6
# PC 90  L53   while (x != 0)
add r8, r1, 2
load r6, [r8]
mov r7, 0
bne r6, r7, 95
jmp 109
# PC 95  L54   x = x >> shift;
add r8, r1, 2
load r6, [r8]
add r8, r1, 3
load r7, [r8]
shr r6, r6, r7
add r8, r1, 2
store [r8], r6
# PC 102  L55   count = count + 1;
add r8, r1, 4
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 4
store [r8], r6
jmp 90
# PC 109  L57   return count;
add r8, r1, 4
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# quotient  |  BuildQuery.ramlang L61
add r8, r1, 1  # PC 117  fn quotient(x, k)  frame 5
store [r8], r3
# PC 119  L62   let q = 0;
mov r6, 0
add r8, r1, 4
store [r8], r6
# PC 122  L63   while (k <= x)
add r8, r1, 3
load r6, [r8]
add r8, r1, 2
load r7, [r8]
ble r6, r7, 128
jmp 142
# PC 128  L64   x = x - k;
add r8, r1, 2
load r6, [r8]
add r8, r1, 3
load r7, [r8]
sub r6, r6, r7
add r8, r1, 2
store [r8], r6
# PC 135  L65   q = q + 1;
add r8, r1, 4
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 4
store [r8], r6
jmp 122
# PC 142  L67   return q;
add r8, r1, 4
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# power  |  BuildQuery.ramlang L71
add r8, r1, 1  # PC 150  fn power(width, exponent)  frame 8
store [r8], r3
# PC 152  L72   return ((0 - 1) >> (width - exponent)) + 1;
mov r6, 0
mov r7, 1
sub r6, r6, r7
add r8, r1, 6
store [r8], r6
add r8, r1, 2
load r6, [r8]
add r8, r1, 3
load r7, [r8]
sub r6, r6, r7
add r8, r1, 7
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r1, 7
load r7, [r8]
shr r6, r6, r7
add r8, r1, 5
store [r8], r6
add r8, r1, 5
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 4
store [r8], r6
add r8, r1, 4
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# retained_size  |  BuildQuery.ramlang L78
add r8, r1, 1  # PC 185  fn retained_size(ctx)  frame 57
store [r8], r3
# PC 187  L79   let n = load(ctx);
add r8, r1, 2
load r6, [r8]
load r6, [r6]
add r8, r1, 3
store [r8], r6
# PC 192  L80   let d = load(ctx + 1);
add r8, r1, 2
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 5
store [r8], r6
add r8, r1, 5
load r6, [r8]
load r6, [r6]
add r8, r1, 4
store [r8], r6
# PC 203  L81   let k = load(ctx + 2);
add r8, r1, 2
load r6, [r8]
mov r7, 2
add r6, r6, r7
add r8, r1, 7
store [r8], r6
add r8, r1, 7
load r6, [r8]
load r6, [r6]
add r8, r1, 6
store [r8], r6
# PC 214  L82   let width = load(ctx + 4);
add r8, r1, 2
load r6, [r8]
mov r7, 4
add r6, r6, r7
add r8, r1, 9
store [r8], r6
add r8, r1, 9
load r6, [r8]
load r6, [r6]
add r8, r1, 8
store [r8], r6
# PC 225  L84   let levels = count_digits(4 * d - 1, 2) + 1;
mov r6, 4
add r8, r1, 4
load r7, [r8]
mul r6, r6, r7
add r8, r1, 13
store [r8], r6
add r8, r1, 13
load r6, [r8]
mov r7, 1
sub r6, r6, r7
add r8, r1, 12
store [r8], r6
sub r6, r2, r0
blt r6, 5, 1
store [r0], r1
add r8, r1, 12
load r6, [r8]
add r8, r0, 2
store [r8], r6
mov r6, 2
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 5
call r3, 85  # PC 249  call count_digits
add r8, r1, 11
store [r8], r4
add r8, r1, 11
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 10
store [r8], r6
# PC 258  L85   let digits = 30 + count_digits(d * k - 1, 1);
add r8, r1, 4
load r6, [r8]
add r8, r1, 6
load r7, [r8]
mul r6, r6, r7
add r8, r1, 17
store [r8], r6
add r8, r1, 17
load r6, [r8]
mov r7, 1
sub r6, r6, r7
add r8, r1, 16
store [r8], r6
sub r6, r2, r0
blt r6, 5, 1
store [r0], r1
add r8, r1, 16
load r6, [r8]
add r8, r0, 2
store [r8], r6
mov r6, 1
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 5
call r3, 85  # PC 283  call count_digits
add r8, r1, 15
store [r8], r4
mov r6, 30
add r8, r1, 15
load r7, [r8]
add r6, r6, r7
add r8, r1, 14
store [r8], r6
# PC 292  L86   let depth = count_digits(n - 1, 1);
add r8, r1, 3
load r6, [r8]
mov r7, 1
sub r6, r6, r7
add r8, r1, 19
store [r8], r6
sub r6, r2, r0
blt r6, 5, 1
store [r0], r1
add r8, r1, 19
load r6, [r8]
add r8, r0, 2
store [r8], r6
mov r6, 1
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 5
call r3, 85  # PC 310  call count_digits
add r8, r1, 18
store [r8], r4
# PC 313  L87   let height = 4096 * depth + 1;
mov r6, 4096
add r8, r1, 18
load r7, [r8]
mul r6, r6, r7
add r8, r1, 21
store [r8], r6
add r8, r1, 21
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 20
store [r8], r6
# PC 325  L88   let copies = power(width, quotient(depth + k - 1, k)) * 7;
add r8, r1, 18
load r6, [r8]
add r8, r1, 6
load r7, [r8]
add r6, r6, r7
add r8, r1, 26
store [r8], r6
add r8, r1, 26
load r6, [r8]
mov r7, 1
sub r6, r6, r7
add r8, r1, 25
store [r8], r6
sub r6, r2, r0
blt r6, 5, 1
store [r0], r1
add r8, r1, 25
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 5
call r3, 117  # PC 351  call quotient
add r8, r1, 24
store [r8], r4
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 8
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 24
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 367  call power
add r8, r1, 23
store [r8], r4
add r8, r1, 23
load r6, [r8]
mov r7, 7
mul r6, r6, r7
add r8, r1, 22
store [r8], r6
# PC 376  L89   let cap = 4096 * (14 + count_digits(k, 1));
sub r6, r2, r0
blt r6, 5, 1
store [r0], r1
add r8, r1, 6
load r6, [r8]
add r8, r0, 2
store [r8], r6
mov r6, 1
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 5
call r3, 85  # PC 388  call count_digits
add r8, r1, 29
store [r8], r4
mov r6, 14
add r8, r1, 29
load r7, [r8]
add r6, r6, r7
add r8, r1, 28
store [r8], r6
mov r6, 4096
add r8, r1, 28
load r7, [r8]
mul r6, r6, r7
add r8, r1, 27
store [r8], r6
# PC 403  L91   let iterations = power(width, 14 * digits);
mov r6, 14
add r8, r1, 14
load r7, [r8]
mul r6, r6, r7
add r8, r1, 31
store [r8], r6
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 8
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 31
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 422  call power
add r8, r1, 30
store [r8], r4
# PC 425  L92   let sample = levels * (iterations * (20 * digits * d)) + levels * d;
mov r6, 20
add r8, r1, 14
load r7, [r8]
mul r6, r6, r7
add r8, r1, 36
store [r8], r6
add r8, r1, 36
load r6, [r8]
add r8, r1, 4
load r7, [r8]
mul r6, r6, r7
add r8, r1, 35
store [r8], r6
add r8, r1, 30
load r6, [r8]
add r8, r1, 35
load r7, [r8]
mul r6, r6, r7
add r8, r1, 34
store [r8], r6
add r8, r1, 10
load r6, [r8]
add r8, r1, 34
load r7, [r8]
mul r6, r6, r7
add r8, r1, 33
store [r8], r6
add r8, r1, 10
load r6, [r8]
add r8, r1, 4
load r7, [r8]
mul r6, r6, r7
add r8, r1, 37
store [r8], r6
add r8, r1, 33
load r6, [r8]
add r8, r1, 37
load r7, [r8]
add r6, r6, r7
add r8, r1, 32
store [r8], r6
# PC 466  L93   let tree = (3 + sample) * (4 * n);
mov r6, 3
add r8, r1, 32
load r7, [r8]
add r6, r6, r7
add r8, r1, 39
store [r8], r6
mov r6, 4
add r8, r1, 3
load r7, [r8]
mul r6, r6, r7
add r8, r1, 40
store [r8], r6
add r8, r1, 39
load r6, [r8]
add r8, r1, 40
load r7, [r8]
mul r6, r6, r7
add r8, r1, 38
store [r8], r6
# PC 485  L94   let kept = 4 * d * n + tree * copies;
mov r6, 4
add r8, r1, 4
load r7, [r8]
mul r6, r6, r7
add r8, r1, 43
store [r8], r6
add r8, r1, 43
load r6, [r8]
add r8, r1, 3
load r7, [r8]
mul r6, r6, r7
add r8, r1, 42
store [r8], r6
add r8, r1, 38
load r6, [r8]
add r8, r1, 22
load r7, [r8]
mul r6, r6, r7
add r8, r1, 44
store [r8], r6
add r8, r1, 42
load r6, [r8]
add r8, r1, 44
load r7, [r8]
add r6, r6, r7
add r8, r1, 41
store [r8], r6
# PC 512  L95   let radius = 70368744177664 * levels * (k * k);
mov r6, 70368744177664
add r8, r1, 10
load r7, [r8]
mul r6, r6, r7
add r8, r1, 46
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r1, 6
load r7, [r8]
mul r6, r6, r7
add r8, r1, 47
store [r8], r6
add r8, r1, 46
load r6, [r8]
add r8, r1, 47
load r7, [r8]
mul r6, r6, r7
add r8, r1, 45
store [r8], r6
# PC 532  L97   store(ctx + 5, kept);
add r8, r1, 2
load r6, [r8]
mov r7, 5
add r6, r6, r7
add r8, r1, 48
store [r8], r6
add r8, r1, 48
load r6, [r8]
add r8, r1, 41
load r7, [r8]
store [r6], r7
# PC 543  L98   store(ctx + 6, levels);
add r8, r1, 2
load r6, [r8]
mov r7, 6
add r6, r6, r7
add r8, r1, 49
store [r8], r6
add r8, r1, 49
load r6, [r8]
add r8, r1, 10
load r7, [r8]
store [r6], r7
# PC 554  L99   store(ctx + 7, digits);
add r8, r1, 2
load r6, [r8]
mov r7, 7
add r6, r6, r7
add r8, r1, 50
store [r8], r6
add r8, r1, 50
load r6, [r8]
add r8, r1, 14
load r7, [r8]
store [r6], r7
# PC 565  L100  store(ctx + 8, height);
add r8, r1, 2
load r6, [r8]
mov r7, 8
add r6, r6, r7
add r8, r1, 51
store [r8], r6
add r8, r1, 51
load r6, [r8]
add r8, r1, 20
load r7, [r8]
store [r6], r7
# PC 576  L101  store(ctx + 9, copies);
add r8, r1, 2
load r6, [r8]
mov r7, 9
add r6, r6, r7
add r8, r1, 52
store [r8], r6
add r8, r1, 52
load r6, [r8]
add r8, r1, 22
load r7, [r8]
store [r6], r7
# PC 587  L102  store(ctx + 10, cap);
add r8, r1, 2
load r6, [r8]
mov r7, 10
add r6, r6, r7
add r8, r1, 53
store [r8], r6
add r8, r1, 53
load r6, [r8]
add r8, r1, 27
load r7, [r8]
store [r6], r7
# PC 598  L103  store(ctx + 11, sample);
add r8, r1, 2
load r6, [r8]
mov r7, 11
add r6, r6, r7
add r8, r1, 54
store [r8], r6
add r8, r1, 54
load r6, [r8]
add r8, r1, 32
load r7, [r8]
store [r6], r7
# PC 609  L104  store(ctx + 12, tree);
add r8, r1, 2
load r6, [r8]
mov r7, 12
add r6, r6, r7
add r8, r1, 55
store [r8], r6
add r8, r1, 55
load r6, [r8]
add r8, r1, 38
load r7, [r8]
store [r6], r7
# PC 620  L105  store(ctx + 13, radius);
add r8, r1, 2
load r6, [r8]
mov r7, 13
add r6, r6, r7
add r8, r1, 56
store [r8], r6
add r8, r1, 56
load r6, [r8]
add r8, r1, 45
load r7, [r8]
store [r6], r7
# PC 631  L106  return kept;
add r8, r1, 41
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# wide_linear  |  BuildQuery.ramlang L115
add r8, r1, 1  # PC 639  fn wide_linear(out, x, a, y, b)  frame 16
store [r8], r3
# PC 641  L116  let i = 0;
mov r6, 0
add r8, r1, 7
store [r8], r6
# PC 644  L117  while (i < 5)
add r8, r1, 7
load r6, [r8]
mov r7, 5
blt r6, r7, 649
jmp 713
# PC 649  L118  store(out + i, a * load(x + i) + b * load(y + i));
add r8, r1, 2
load r6, [r8]
add r8, r1, 7
load r7, [r8]
add r6, r6, r7
add r8, r1, 8
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r1, 7
load r7, [r8]
add r6, r6, r7
add r8, r1, 12
store [r8], r6
add r8, r1, 12
load r6, [r8]
load r6, [r6]
add r8, r1, 11
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r1, 11
load r7, [r8]
mul r6, r6, r7
add r8, r1, 10
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r1, 7
load r7, [r8]
add r6, r6, r7
add r8, r1, 15
store [r8], r6
add r8, r1, 15
load r6, [r8]
load r6, [r6]
add r8, r1, 14
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r1, 14
load r7, [r8]
mul r6, r6, r7
add r8, r1, 13
store [r8], r6
add r8, r1, 10
load r6, [r8]
add r8, r1, 13
load r7, [r8]
add r6, r6, r7
add r8, r1, 9
store [r8], r6
add r8, r1, 8
load r6, [r8]
add r8, r1, 9
load r7, [r8]
store [r6], r7
# PC 706  L119  i = i + 1;
add r8, r1, 7
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 7
store [r8], r6
jmp 644
# PC 713  L121  return out;
add r8, r1, 2
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# wide_split  |  BuildQuery.ramlang L126
add r8, r1, 1  # PC 721  fn wide_split(out, a, b, c, width)  frame 23
store [r8], r3
# PC 723  L127  let half = width >> 1;
add r8, r1, 6
load r6, [r8]
mov r7, 1
shr r6, r6, r7
add r8, r1, 7
store [r8], r6
# PC 729  L128  let radix = power(width, half);
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 6
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 742  call power
add r8, r1, 8
store [r8], r4
# PC 745  L129  let extra = power(width, width % 2);
add r8, r1, 6
load r6, [r8]
mov r7, 2
mod r6, r6, r7
add r8, r1, 10
store [r8], r6
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 6
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 10
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 764  call power
add r8, r1, 9
store [r8], r4
# PC 767  L130  store(out, a % radix);
add r8, r1, 3
load r6, [r8]
add r8, r1, 8
load r7, [r8]
mod r6, r6, r7
add r8, r1, 11
store [r8], r6
add r8, r1, 2
load r6, [r8]
add r8, r1, 11
load r7, [r8]
store [r6], r7
# PC 779  L131  store(out + 1, a >> half);
add r8, r1, 2
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 12
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r1, 7
load r7, [r8]
shr r6, r6, r7
add r8, r1, 13
store [r8], r6
add r8, r1, 12
load r6, [r8]
add r8, r1, 13
load r7, [r8]
store [r6], r7
# PC 797  L132  store(out + 2, extra * (b % radix));
add r8, r1, 2
load r6, [r8]
mov r7, 2
add r6, r6, r7
add r8, r1, 14
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r1, 8
load r7, [r8]
mod r6, r6, r7
add r8, r1, 16
store [r8], r6
add r8, r1, 9
load r6, [r8]
add r8, r1, 16
load r7, [r8]
mul r6, r6, r7
add r8, r1, 15
store [r8], r6
add r8, r1, 14
load r6, [r8]
add r8, r1, 15
load r7, [r8]
store [r6], r7
# PC 822  L133  store(out + 3, extra * (b >> half));
add r8, r1, 2
load r6, [r8]
mov r7, 3
add r6, r6, r7
add r8, r1, 17
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r1, 7
load r7, [r8]
shr r6, r6, r7
add r8, r1, 19
store [r8], r6
add r8, r1, 9
load r6, [r8]
add r8, r1, 19
load r7, [r8]
mul r6, r6, r7
add r8, r1, 18
store [r8], r6
add r8, r1, 17
load r6, [r8]
add r8, r1, 18
load r7, [r8]
store [r6], r7
# PC 847  L134  store(out + 4, extra * extra * c);
add r8, r1, 2
load r6, [r8]
mov r7, 4
add r6, r6, r7
add r8, r1, 20
store [r8], r6
add r8, r1, 9
load r6, [r8]
add r8, r1, 9
load r7, [r8]
mul r6, r6, r7
add r8, r1, 22
store [r8], r6
add r8, r1, 22
load r6, [r8]
add r8, r1, 5
load r7, [r8]
mul r6, r6, r7
add r8, r1, 21
store [r8], r6
add r8, r1, 20
load r6, [r8]
add r8, r1, 21
load r7, [r8]
store [r6], r7
# PC 872  L135  return out;
add r8, r1, 2
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# wide_input  |  BuildQuery.ramlang L139
add r8, r1, 1  # PC 880  fn wide_input(out, ptr, width)  frame 15
store [r8], r3
# PC 882  L140  let sign = load(ptr);
add r8, r1, 3
load r6, [r8]
load r6, [r6]
add r8, r1, 5
store [r8], r6
# PC 887  L141  wide_split(out, load(ptr + 1), load(ptr + 2), load(ptr + 3), width);
add r8, r1, 3
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 8
store [r8], r6
add r8, r1, 8
load r6, [r8]
load r6, [r6]
add r8, r1, 7
store [r8], r6
add r8, r1, 3
load r6, [r8]
mov r7, 2
add r6, r6, r7
add r8, r1, 10
store [r8], r6
add r8, r1, 10
load r6, [r8]
load r6, [r6]
add r8, r1, 9
store [r8], r6
add r8, r1, 3
load r6, [r8]
mov r7, 3
add r6, r6, r7
add r8, r1, 12
store [r8], r6
add r8, r1, 12
load r6, [r8]
load r6, [r6]
add r8, r1, 11
store [r8], r6
sub r6, r2, r0
blt r6, 23, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 9
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 11
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 23
call r3, 721  # PC 945  call wide_split
add r8, r1, 6
store [r8], r4
# PC 948  L142  if (sign != 0)
add r8, r1, 5
load r6, [r8]
mov r7, 0
bne r6, r7, 953
jmp 985
# PC 953  L143  wide_linear(out, out, 0 - 1, out, 0);
mov r6, 0
mov r7, 1
sub r6, r6, r7
add r8, r1, 14
store [r8], r6
sub r6, r2, r0
blt r6, 16, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 2
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 14
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 2
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r6, 0
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 16
call r3, 639  # PC 982  call wide_linear
add r8, r1, 13
store [r8], r4
# PC 985  L145  return out;
add r8, r1, 2
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# wide_unit  |  BuildQuery.ramlang L149
add r8, r1, 1  # PC 993  fn wide_unit(out, precision, width)  frame 8
store [r8], r3
# PC 995  L150  let high = 0;
mov r6, 0
add r8, r1, 5
store [r8], r6
# PC 998  L151  if (precision == width)
add r8, r1, 3
load r6, [r8]
add r8, r1, 4
load r7, [r8]
beq r6, r7, 1004
jmp 1007
# PC 1004  L152  high = 1;
mov r6, 1
add r8, r1, 5
store [r8], r6
# PC 1007  L154  return wide_split(out, power(width, precision), high, 0, width);
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 4
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 1020  call power
add r8, r1, 7
store [r8], r4
sub r6, r2, r0
blt r6, 23, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 4
store [r8], r6
mov r6, 0
add r8, r0, 5
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 23
call r3, 721  # PC 1047  call wide_split
add r8, r1, 6
store [r8], r4
add r8, r1, 6
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# wide_ge  |  BuildQuery.ramlang L158
add r8, r1, 1  # PC 1058  fn wide_ge(x, y, factor, width)  frame 19
store [r8], r3
# PC 1060  L159  let t = load(x) - factor * load(y);
add r8, r1, 2
load r6, [r8]
load r6, [r6]
add r8, r1, 7
store [r8], r6
add r8, r1, 3
load r6, [r8]
load r6, [r6]
add r8, r1, 9
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r1, 9
load r7, [r8]
mul r6, r6, r7
add r8, r1, 8
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r1, 8
load r7, [r8]
sub r6, r6, r7
add r8, r1, 6
store [r8], r6
# PC 1084  L160  let i = 1;
mov r6, 1
add r8, r1, 10
store [r8], r6
# PC 1087  L161  while (i < 5)
add r8, r1, 10
load r6, [r8]
mov r7, 5
blt r6, r7, 1092
jmp 1157
# PC 1092  L162  t = carry(t, load(x + i) - factor * load(y + i), width);
add r8, r1, 2
load r6, [r8]
add r8, r1, 10
load r7, [r8]
add r6, r6, r7
add r8, r1, 13
store [r8], r6
add r8, r1, 13
load r6, [r8]
load r6, [r6]
add r8, r1, 12
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r1, 10
load r7, [r8]
add r6, r6, r7
add r8, r1, 16
store [r8], r6
add r8, r1, 16
load r6, [r8]
load r6, [r6]
add r8, r1, 15
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r1, 15
load r7, [r8]
mul r6, r6, r7
add r8, r1, 14
store [r8], r6
add r8, r1, 12
load r6, [r8]
add r8, r1, 14
load r7, [r8]
sub r6, r6, r7
add r8, r1, 11
store [r8], r6
sub r6, r2, r0
blt r6, 14, 1
store [r0], r1
add r8, r1, 6
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 11
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 4
store [r8], r6
mov r1, r0
add r0, r0, 14
call r3, 3  # PC 1147  call carry
add r8, r1, 6
store [r8], r4
# PC 1150  L163  i = i + 1;
add r8, r1, 10
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 10
store [r8], r6
jmp 1087
# PC 1157  L165  if (t < power(width, width - 1))
add r8, r1, 5
load r6, [r8]
mov r7, 1
sub r6, r6, r7
add r8, r1, 18
store [r8], r6
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 5
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 18
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 1176  call power
add r8, r1, 17
store [r8], r4
add r8, r1, 6
load r6, [r8]
add r8, r1, 17
load r7, [r8]
blt r6, r7, 1185
jmp 1192
# PC 1185  L166  return 1;
mov r4, 1
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
# PC 1192  L168  return 0;
mov r4, 0
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# wide_abs  |  BuildQuery.ramlang L172
add r8, r1, 1  # PC 1199  fn wide_abs(out, x, width)  frame 8
store [r8], r3
# PC 1201  L173  let a = 1;
mov r6, 1
add r8, r1, 5
store [r8], r6
# PC 1204  L174  if (wide_ge(x, x, 0, width) == 0)
sub r6, r2, r0
blt r6, 19, 1
store [r0], r1
add r8, r1, 3
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r6, 0
add r8, r0, 4
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r1, r0
add r0, r0, 19
call r3, 1058  # PC 1224  call wide_ge
add r8, r1, 6
store [r8], r4
add r8, r1, 6
load r6, [r8]
mov r7, 0
beq r6, r7, 1232
jmp 1237
# PC 1232  L175  a = 0 - 1;
mov r6, 0
mov r7, 1
sub r6, r6, r7
add r8, r1, 5
store [r8], r6
# PC 1237  L177  return wide_linear(out, x, a, x, 0);
sub r6, r2, r0
blt r6, 16, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r6, 0
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 16
call r3, 639  # PC 1261  call wide_linear
add r8, r1, 7
store [r8], r4
add r8, r1, 7
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# wide_max  |  BuildQuery.ramlang L181
add r8, r1, 1  # PC 1272  fn wide_max(out, x, y, width)  frame 9
store [r8], r3
# PC 1274  L182  if (wide_ge(x, y, 1, width) == 1)
sub r6, r2, r0
blt r6, 19, 1
store [r0], r1
add r8, r1, 3
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r6, 1
add r8, r0, 4
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r1, r0
add r0, r0, 19
call r3, 1058  # PC 1294  call wide_ge
add r8, r1, 6
store [r8], r4
add r8, r1, 6
load r6, [r8]
mov r7, 1
beq r6, r7, 1302
jmp 1336
# PC 1302  L183  return wide_linear(out, x, 1, x, 0);
sub r6, r2, r0
blt r6, 16, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r6, 1
add r8, r0, 4
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r6, 0
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 16
call r3, 639  # PC 1325  call wide_linear
add r8, r1, 7
store [r8], r4
add r8, r1, 7
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
# PC 1336  L185  return wide_linear(out, y, 1, y, 0);
sub r6, r2, r0
blt r6, 16, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r6, 1
add r8, r0, 4
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r6, 0
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 16
call r3, 639  # PC 1359  call wide_linear
add r8, r1, 8
store [r8], r4
add r8, r1, 8
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# wide_div  |  BuildQuery.ramlang L190
add r8, r1, 1  # PC 1370  fn wide_div(x, den, bits, width)  frame 12
store [r8], r3
# PC 1372  L191  let z = power(width, bits);
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 5
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 1385  call power
add r8, r1, 6
store [r8], r4
# PC 1388  L192  let lo = 0 - z;
mov r6, 0
add r8, r1, 6
load r7, [r8]
sub r6, r6, r7
add r8, r1, 7
store [r8], r6
# PC 1394  L193  let step = z + z;
add r8, r1, 6
load r6, [r8]
add r8, r1, 6
load r7, [r8]
add r6, r6, r7
add r8, r1, 8
store [r8], r6
# PC 1401  L194  let rounds = bits + 2;
add r8, r1, 4
load r6, [r8]
mov r7, 2
add r6, r6, r7
add r8, r1, 9
store [r8], r6
# PC 1407  L195  while (rounds != 0)
add r8, r1, 9
load r6, [r8]
mov r7, 0
bne r6, r7, 1412
jmp 1465
# PC 1412  L196  let mid = lo + step;
add r8, r1, 7
load r6, [r8]
add r8, r1, 8
load r7, [r8]
add r6, r6, r7
add r8, r1, 10
store [r8], r6
# PC 1419  L197  if (wide_ge(x, den, mid, width) == 1)
sub r6, r2, r0
blt r6, 19, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 10
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r1, r0
add r0, r0, 19
call r3, 1058  # PC 1440  call wide_ge
add r8, r1, 11
store [r8], r4
add r8, r1, 11
load r6, [r8]
mov r7, 1
beq r6, r7, 1448
jmp 1452
# PC 1448  L198  lo = mid;
add r8, r1, 10
load r6, [r8]
add r8, r1, 7
store [r8], r6
# PC 1452  L200  step = step >> 1;
add r8, r1, 8
load r6, [r8]
mov r7, 1
shr r6, r6, r7
add r8, r1, 8
store [r8], r6
# PC 1458  L201  rounds = rounds - 1;
add r8, r1, 9
load r6, [r8]
mov r7, 1
sub r6, r6, r7
add r8, r1, 9
store [r8], r6
jmp 1407
# PC 1465  L203  return lo;
add r8, r1, 7
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# difference  |  BuildQuery.ramlang L210
add r8, r1, 1  # PC 1473  fn difference(tmp, x, y, i, width)  frame 15
store [r8], r3
# PC 1475  L211  let offset = 4 * i;
mov r6, 4
add r8, r1, 5
load r7, [r8]
mul r6, r6, r7
add r8, r1, 7
store [r8], r6
# PC 1481  L212  let other = tmp + 5;
add r8, r1, 2
load r6, [r8]
mov r7, 5
add r6, r6, r7
add r8, r1, 8
store [r8], r6
# PC 1487  L213  wide_input(tmp, x + offset, width);
add r8, r1, 3
load r6, [r8]
add r8, r1, 7
load r7, [r8]
add r6, r6, r7
add r8, r1, 10
store [r8], r6
sub r6, r2, r0
blt r6, 15, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 10
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r0, 4
store [r8], r6
mov r1, r0
add r0, r0, 15
call r3, 880  # PC 1511  call wide_input
add r8, r1, 9
store [r8], r4
# PC 1514  L214  wide_input(other, y + offset, width);
add r8, r1, 4
load r6, [r8]
add r8, r1, 7
load r7, [r8]
add r6, r6, r7
add r8, r1, 12
store [r8], r6
sub r6, r2, r0
blt r6, 15, 1
store [r0], r1
add r8, r1, 8
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 12
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r0, 4
store [r8], r6
mov r1, r0
add r0, r0, 15
call r3, 880  # PC 1538  call wide_input
add r8, r1, 11
store [r8], r4
# PC 1541  L215  return wide_linear(tmp, tmp, 1, other, 0 - 1);
mov r6, 0
mov r7, 1
sub r6, r6, r7
add r8, r1, 14
store [r8], r6
sub r6, r2, r0
blt r6, 16, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 2
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r6, 1
add r8, r0, 4
store [r8], r6
add r8, r1, 8
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 14
load r6, [r8]
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 16
call r3, 639  # PC 1570  call wide_linear
add r8, r1, 13
store [r8], r4
add r8, r1, 13
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# scan  |  BuildQuery.ramlang L219
add r8, r1, 1  # PC 1581  fn scan(den, tmp, x, y, d, width)  frame 12
store [r8], r3
# PC 1583  L220  let i = 0;
mov r6, 0
add r8, r1, 8
store [r8], r6
# PC 1586  L221  while (i < d)
add r8, r1, 8
load r6, [r8]
add r8, r1, 6
load r7, [r8]
blt r6, r7, 1592
jmp 1671
# PC 1592  L222  difference(tmp, x, y, i, width);
sub r6, r2, r0
blt r6, 15, 1
store [r0], r1
add r8, r1, 3
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 8
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 15
call r3, 1473  # PC 1617  call difference
add r8, r1, 9
store [r8], r4
# PC 1620  L223  wide_abs(tmp, tmp, width);
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 3
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 4
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 1199  # PC 1637  call wide_abs
add r8, r1, 10
store [r8], r4
# PC 1640  L224  wide_max(den, den, tmp, width);
sub r6, r2, r0
blt r6, 9, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 2
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r1, r0
add r0, r0, 9
call r3, 1272  # PC 1661  call wide_max
add r8, r1, 11
store [r8], r4
# PC 1664  L225  i = i + 1;
add r8, r1, 8
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 8
store [r8], r6
jmp 1586
# PC 1671  L227  return den;
add r8, r1, 2
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# fill_grid  |  BuildQuery.ramlang L231
add r8, r1, 1  # PC 1679  fn fill_grid(buf, den, tmp, x, y, d, width, bits, factor)  frame 16
store [r8], r3
# PC 1681  L232  let i = 0;
mov r6, 0
add r8, r1, 11
store [r8], r6
# PC 1684  L233  while (i < d)
add r8, r1, 11
load r6, [r8]
add r8, r1, 7
load r7, [r8]
blt r6, r7, 1690
jmp 1788
# PC 1690  L234  difference(tmp, x, y, i, width);
sub r6, r2, r0
blt r6, 15, 1
store [r0], r1
add r8, r1, 4
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 11
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 8
load r6, [r8]
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 15
call r3, 1473  # PC 1715  call difference
add r8, r1, 12
store [r8], r4
# PC 1718  L235  wide_linear(tmp, tmp, factor, tmp, 0);
sub r6, r2, r0
blt r6, 16, 1
store [r0], r1
add r8, r1, 4
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 10
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r6, 0
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 16
call r3, 639  # PC 1742  call wide_linear
add r8, r1, 13
store [r8], r4
# PC 1745  L236  store(buf + i, wide_div(tmp, den, bits, width));
add r8, r1, 2
load r6, [r8]
add r8, r1, 11
load r7, [r8]
add r6, r6, r7
add r8, r1, 14
store [r8], r6
sub r6, r2, r0
blt r6, 12, 1
store [r0], r1
add r8, r1, 4
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 9
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 8
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r1, r0
add r0, r0, 12
call r3, 1370  # PC 1773  call wide_div
add r8, r1, 15
store [r8], r4
add r8, r1, 14
load r6, [r8]
add r8, r1, 15
load r7, [r8]
store [r6], r7
# PC 1781  L237  i = i + 1;
add r8, r1, 11
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 11
store [r8], r6
jmp 1684
# PC 1788  L239  return buf;
add r8, r1, 2
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# measure  |  BuildQuery.ramlang L244
add r8, r1, 1  # PC 1796  fn measure(ctx, x, y)  frame 30
store [r8], r3
# PC 1798  L245  let d = load(ctx + 1);
add r8, r1, 2
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 6
store [r8], r6
add r8, r1, 6
load r6, [r8]
load r6, [r6]
add r8, r1, 5
store [r8], r6
# PC 1809  L246  let width = load(ctx + 4);
add r8, r1, 2
load r6, [r8]
mov r7, 4
add r6, r6, r7
add r8, r1, 8
store [r8], r6
add r8, r1, 8
load r6, [r8]
load r6, [r6]
add r8, r1, 7
store [r8], r6
# PC 1820  L247  let bits = 32 * load(ctx + 7);
add r8, r1, 2
load r6, [r8]
mov r7, 7
add r6, r6, r7
add r8, r1, 11
store [r8], r6
add r8, r1, 11
load r6, [r8]
load r6, [r6]
add r8, r1, 10
store [r8], r6
mov r6, 32
add r8, r1, 10
load r7, [r8]
mul r6, r6, r7
add r8, r1, 9
store [r8], r6
# PC 1837  L248  let factor = power(width, bits);
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 7
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 9
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 1850  call power
add r8, r1, 12
store [r8], r4
# PC 1853  L249  let den = ctx + 14;
add r8, r1, 2
load r6, [r8]
mov r7, 14
add r6, r6, r7
add r8, r1, 13
store [r8], r6
# PC 1859  L250  let base = ctx + 19;
add r8, r1, 2
load r6, [r8]
mov r7, 19
add r6, r6, r7
add r8, r1, 14
store [r8], r6
# PC 1865  L251  let tmp = ctx + 24;
add r8, r1, 2
load r6, [r8]
mov r7, 24
add r6, r6, r7
add r8, r1, 15
store [r8], r6
# PC 1871  L252  wide_unit(den, load(ctx + 3), width);
add r8, r1, 2
load r6, [r8]
mov r7, 3
add r6, r6, r7
add r8, r1, 18
store [r8], r6
add r8, r1, 18
load r6, [r8]
load r6, [r6]
add r8, r1, 17
store [r8], r6
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 13
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 17
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 4
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 993  # PC 1899  call wide_unit
add r8, r1, 16
store [r8], r4
# PC 1902  L253  wide_linear(den, den, load(ctx + 13), den, 0);
add r8, r1, 2
load r6, [r8]
mov r7, 13
add r6, r6, r7
add r8, r1, 21
store [r8], r6
add r8, r1, 21
load r6, [r8]
load r6, [r6]
add r8, r1, 20
store [r8], r6
sub r6, r2, r0
blt r6, 16, 1
store [r0], r1
add r8, r1, 13
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 13
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 20
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 13
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r6, 0
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 16
call r3, 639  # PC 1937  call wide_linear
add r8, r1, 19
store [r8], r4
# PC 1940  L254  wide_linear(base, den, factor, den, 0);
sub r6, r2, r0
blt r6, 16, 1
store [r0], r1
add r8, r1, 14
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 13
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 12
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 13
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r6, 0
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 16
call r3, 639  # PC 1964  call wide_linear
add r8, r1, 22
store [r8], r4
# PC 1967  L255  scan(den, tmp, x, y, d, width);
sub r6, r2, r0
blt r6, 12, 1
store [r0], r1
add r8, r1, 13
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 15
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 6
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 7
store [r8], r6
mov r1, r0
add r0, r0, 12
call r3, 1581  # PC 1996  call scan
add r8, r1, 23
store [r8], r4
# PC 1999  L256  let buf = fill_grid(ctx - d, den, tmp, x, y, d, width, bits, factor);
add r8, r1, 2
load r6, [r8]
add r8, r1, 5
load r7, [r8]
sub r6, r6, r7
add r8, r1, 25
store [r8], r6
sub r6, r2, r0
blt r6, 16, 1
store [r0], r1
add r8, r1, 25
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 13
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 15
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 6
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 7
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 8
store [r8], r6
add r8, r1, 9
load r6, [r8]
add r8, r0, 9
store [r8], r6
add r8, r1, 12
load r6, [r8]
add r8, r0, 10
store [r8], r6
mov r1, r0
add r0, r0, 16
call r3, 1679  # PC 2047  call fill_grid
add r8, r1, 24
store [r8], r4
# PC 2050  L257  let value = norm(buf) + d + 1;
sub r6, r2, r0
blt r6, 3, 1
store [r0], r1
add r8, r1, 24
load r6, [r8]
add r8, r0, 2
store [r8], r6
mov r1, r0
add r0, r0, 3
call r3, 71  # PC 2059  call norm
add r8, r1, 28
store [r8], r4
add r8, r1, 28
load r6, [r8]
add r8, r1, 5
load r7, [r8]
add r6, r6, r7
add r8, r1, 27
store [r8], r6
add r8, r1, 27
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 26
store [r8], r6
# PC 2075  L258  return wide_linear(den, den, value, den, 0);
sub r6, r2, r0
blt r6, 16, 1
store [r0], r1
add r8, r1, 13
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 13
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 26
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 13
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r6, 0
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 16
call r3, 639  # PC 2099  call wide_linear
add r8, r1, 29
store [r8], r4
add r8, r1, 29
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# check  |  BuildQuery.ramlang L262
add r8, r1, 1  # PC 2110  fn check(ctx, x, y, multiplier)  frame 12
store [r8], r3
# PC 2112  L263  let dist = measure(ctx, x, y);
sub r6, r2, r0
blt r6, 30, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 4
store [r8], r6
mov r1, r0
add r0, r0, 30
call r3, 1796  # PC 2129  call measure
add r8, r1, 6
store [r8], r4
# PC 2132  L264  let base = ctx + 19;
add r8, r1, 2
load r6, [r8]
mov r7, 19
add r6, r6, r7
add r8, r1, 7
store [r8], r6
# PC 2138  L265  wide_linear(base, base, multiplier, base, 0);
sub r6, r2, r0
blt r6, 16, 1
store [r0], r1
add r8, r1, 7
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r6, 0
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 16
call r3, 639  # PC 2162  call wide_linear
add r8, r1, 8
store [r8], r4
# PC 2165  L266  return wide_ge(base, dist, 1, load(ctx + 4));
add r8, r1, 2
load r6, [r8]
mov r7, 4
add r6, r6, r7
add r8, r1, 11
store [r8], r6
add r8, r1, 11
load r6, [r8]
load r6, [r6]
add r8, r1, 10
store [r8], r6
sub r6, r2, r0
blt r6, 19, 1
store [r0], r1
add r8, r1, 7
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r6, 1
add r8, r0, 4
store [r8], r6
add r8, r1, 10
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r1, r0
add r0, r0, 19
call r3, 1058  # PC 2196  call wide_ge
add r8, r1, 9
store [r8], r4
add r8, r1, 9
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# normalize  |  BuildQuery.ramlang L270
add r8, r1, 1  # PC 2207  fn normalize(ctx, x, y)  frame 10
store [r8], r3
# PC 2209  L271  let dist = measure(ctx, x, y);
sub r6, r2, r0
blt r6, 30, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 4
store [r8], r6
mov r1, r0
add r0, r0, 30
call r3, 1796  # PC 2226  call measure
add r8, r1, 5
store [r8], r4
# PC 2229  L272  return wide_max(dist, ctx + 19, dist, load(ctx + 4));
add r8, r1, 2
load r6, [r8]
mov r7, 19
add r6, r6, r7
add r8, r1, 7
store [r8], r6
add r8, r1, 2
load r6, [r8]
mov r7, 4
add r6, r6, r7
add r8, r1, 9
store [r8], r6
add r8, r1, 9
load r6, [r8]
load r6, [r6]
add r8, r1, 8
store [r8], r6
sub r6, r2, r0
blt r6, 9, 1
store [r0], r1
add r8, r1, 5
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 8
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r1, r0
add r0, r0, 9
call r3, 1272  # PC 2267  call wide_max
add r8, r1, 6
store [r8], r4
add r8, r1, 6
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# nonnegative  |  BuildQuery.ramlang L279
add r8, r1, 1  # PC 2278  fn nonnegative(width, value)  frame 6
store [r8], r3
# PC 2280  L280  if (value < power(width, width - 1))
add r8, r1, 2
load r6, [r8]
mov r7, 1
sub r6, r6, r7
add r8, r1, 5
store [r8], r6
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 2299  call power
add r8, r1, 4
store [r8], r4
add r8, r1, 3
load r6, [r8]
add r8, r1, 4
load r7, [r8]
blt r6, r7, 2308
jmp 2315
# PC 2308  L281  return 1;
mov r4, 1
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
# PC 2315  L283  return 0;
mov r4, 0
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# signed_shift  |  BuildQuery.ramlang L287
add r8, r1, 1  # PC 2322  fn signed_shift(width, value, count)  frame 12
store [r8], r3
# PC 2324  L288  if (nonnegative(width, value) == 1)
sub r6, r2, r0
blt r6, 6, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 6
call r3, 2278  # PC 2337  call nonnegative
add r8, r1, 5
store [r8], r4
add r8, r1, 5
load r6, [r8]
mov r7, 1
beq r6, r7, 2345
jmp 2360
# PC 2345  L289  return value >> count;
add r8, r1, 3
load r6, [r8]
add r8, r1, 4
load r7, [r8]
shr r6, r6, r7
add r8, r1, 6
store [r8], r6
add r8, r1, 6
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
# PC 2360  L291  return 0 - ((0 - value - 1) >> count) - 1;
mov r6, 0
add r8, r1, 3
load r7, [r8]
sub r6, r6, r7
add r8, r1, 11
store [r8], r6
add r8, r1, 11
load r6, [r8]
mov r7, 1
sub r6, r6, r7
add r8, r1, 10
store [r8], r6
add r8, r1, 10
load r6, [r8]
add r8, r1, 4
load r7, [r8]
shr r6, r6, r7
add r8, r1, 9
store [r8], r6
mov r6, 0
add r8, r1, 9
load r7, [r8]
sub r6, r6, r7
add r8, r1, 8
store [r8], r6
add r8, r1, 8
load r6, [r8]
mov r7, 1
sub r6, r6, r7
add r8, r1, 7
store [r8], r6
add r8, r1, 7
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# sample_at  |  BuildQuery.ramlang L296
add r8, r1, 1  # PC 2399  fn sample_at(iter, draw, i, width, u, axis, delta)  frame 22
store [r8], r3
# PC 2401  L297  let j = load(draw + i) % power(width, 10 * u);
add r8, r1, 3
load r6, [r8]
add r8, r1, 4
load r7, [r8]
add r6, r6, r7
add r8, r1, 11
store [r8], r6
add r8, r1, 11
load r6, [r8]
load r6, [r6]
add r8, r1, 10
store [r8], r6
mov r6, 10
add r8, r1, 6
load r7, [r8]
mul r6, r6, r7
add r8, r1, 13
store [r8], r6
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 5
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 13
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 2432  call power
add r8, r1, 12
store [r8], r4
add r8, r1, 10
load r6, [r8]
add r8, r1, 12
load r7, [r8]
mod r6, r6, r7
add r8, r1, 9
store [r8], r6
# PC 2442  L298  let v = load(iter + i) * power(width, 4 * u) + 16 * (j + 1);
add r8, r1, 2
load r6, [r8]
add r8, r1, 4
load r7, [r8]
add r6, r6, r7
add r8, r1, 17
store [r8], r6
add r8, r1, 17
load r6, [r8]
load r6, [r6]
add r8, r1, 16
store [r8], r6
mov r6, 4
add r8, r1, 6
load r7, [r8]
mul r6, r6, r7
add r8, r1, 19
store [r8], r6
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 5
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 19
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 2473  call power
add r8, r1, 18
store [r8], r4
add r8, r1, 16
load r6, [r8]
add r8, r1, 18
load r7, [r8]
mul r6, r6, r7
add r8, r1, 15
store [r8], r6
add r8, r1, 9
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 21
store [r8], r6
mov r6, 16
add r8, r1, 21
load r7, [r8]
mul r6, r6, r7
add r8, r1, 20
store [r8], r6
add r8, r1, 15
load r6, [r8]
add r8, r1, 20
load r7, [r8]
add r6, r6, r7
add r8, r1, 14
store [r8], r6
# PC 2502  L299  if (i == axis)
add r8, r1, 4
load r6, [r8]
add r8, r1, 7
load r7, [r8]
beq r6, r7, 2508
jmp 2515
# PC 2508  L300  v = v + delta;
add r8, r1, 14
load r6, [r8]
add r8, r1, 8
load r7, [r8]
add r6, r6, r7
add r8, r1, 14
store [r8], r6
# PC 2515  L302  return v;
add r8, r1, 14
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# objective_word  |  BuildQuery.ramlang L306
add r8, r1, 1  # PC 2523  fn objective_word(den, tmp, divisor, x, y, i, width, u, level, v, scale)  frame 26
store [r8], r3
# PC 2525  L307  difference(tmp, x, y, i, width);
sub r6, r2, r0
blt r6, 15, 1
store [r0], r1
add r8, r1, 3
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 8
load r6, [r8]
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 15
call r3, 1473  # PC 2550  call difference
add r8, r1, 13
store [r8], r4
# PC 2553  L308  wide_linear(tmp, tmp, power(width, 32 * u), tmp, 0);
mov r6, 32
add r8, r1, 9
load r7, [r8]
mul r6, r6, r7
add r8, r1, 16
store [r8], r6
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 8
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 16
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 2572  call power
add r8, r1, 15
store [r8], r4
sub r6, r2, r0
blt r6, 16, 1
store [r0], r1
add r8, r1, 3
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 15
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r6, 0
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 16
call r3, 639  # PC 2599  call wide_linear
add r8, r1, 14
store [r8], r4
# PC 2602  L309  let weight = v * power(width, level);
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 8
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 10
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 2615  call power
add r8, r1, 18
store [r8], r4
add r8, r1, 11
load r6, [r8]
add r8, r1, 18
load r7, [r8]
mul r6, r6, r7
add r8, r1, 17
store [r8], r6
# PC 2625  L310  wide_linear(tmp, tmp, scale, den, 0 - weight);
mov r6, 0
add r8, r1, 17
load r7, [r8]
sub r6, r6, r7
add r8, r1, 20
store [r8], r6
sub r6, r2, r0
blt r6, 16, 1
store [r0], r1
add r8, r1, 3
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 12
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 2
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 20
load r6, [r8]
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 16
call r3, 639  # PC 2656  call wide_linear
add r8, r1, 19
store [r8], r4
# PC 2659  L311  wide_linear(tmp, tmp, power(width, 31 * u), tmp, 0);
mov r6, 31
add r8, r1, 9
load r7, [r8]
mul r6, r6, r7
add r8, r1, 23
store [r8], r6
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 8
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 23
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 2678  call power
add r8, r1, 22
store [r8], r4
sub r6, r2, r0
blt r6, 16, 1
store [r0], r1
add r8, r1, 3
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 22
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r6, 0
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 16
call r3, 639  # PC 2705  call wide_linear
add r8, r1, 21
store [r8], r4
# PC 2708  L312  return wide_div(tmp, divisor, 32 * u, width);
mov r6, 32
add r8, r1, 9
load r7, [r8]
mul r6, r6, r7
add r8, r1, 25
store [r8], r6
sub r6, r2, r0
blt r6, 12, 1
store [r0], r1
add r8, r1, 3
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 25
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 8
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r1, r0
add r0, r0, 12
call r3, 1370  # PC 2735  call wide_div
add r8, r1, 24
store [r8], r4
add r8, r1, 24
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# objective_reply  |  BuildQuery.ramlang L316
add r8, r1, 1  # PC 2746  fn objective_reply(width, u, value, squares)  frame 18
store [r8], r3
# PC 2748  L317  let r = 512 * power(width, 7 * u) * value + squares + 16 * power(width, 12 * u);
mov r6, 7
add r8, r1, 3
load r7, [r8]
mul r6, r6, r7
add r8, r1, 11
store [r8], r6
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 11
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 2767  call power
add r8, r1, 10
store [r8], r4
mov r6, 512
add r8, r1, 10
load r7, [r8]
mul r6, r6, r7
add r8, r1, 9
store [r8], r6
add r8, r1, 9
load r6, [r8]
add r8, r1, 4
load r7, [r8]
mul r6, r6, r7
add r8, r1, 8
store [r8], r6
add r8, r1, 8
load r6, [r8]
add r8, r1, 5
load r7, [r8]
add r6, r6, r7
add r8, r1, 7
store [r8], r6
mov r6, 12
add r8, r1, 3
load r7, [r8]
mul r6, r6, r7
add r8, r1, 14
store [r8], r6
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 14
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 2809  call power
add r8, r1, 13
store [r8], r4
mov r6, 16
add r8, r1, 13
load r7, [r8]
mul r6, r6, r7
add r8, r1, 12
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r1, 12
load r7, [r8]
add r6, r6, r7
add r8, r1, 6
store [r8], r6
# PC 2825  L318  return signed_shift(width, r, 12 * u + 5);
mov r6, 12
add r8, r1, 3
load r7, [r8]
mul r6, r6, r7
add r8, r1, 17
store [r8], r6
add r8, r1, 17
load r6, [r8]
mov r7, 5
add r6, r6, r7
add r8, r1, 16
store [r8], r6
sub r6, r2, r0
blt r6, 12, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 16
load r6, [r8]
add r8, r0, 4
store [r8], r6
mov r1, r0
add r0, r0, 12
call r3, 2322  # PC 2854  call signed_shift
add r8, r1, 15
store [r8], r4
add r8, r1, 15
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# evaluate_at  |  BuildQuery.ramlang L322
add r8, r1, 1  # PC 2865  fn evaluate_at(ctx, x, y, level, draw, axis, delta)  frame 33
store [r8], r3
# PC 2867  L323  let d = load(ctx + 1);
add r8, r1, 2
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 10
store [r8], r6
add r8, r1, 10
load r6, [r8]
load r6, [r6]
add r8, r1, 9
store [r8], r6
# PC 2878  L324  let width = load(ctx + 4);
add r8, r1, 2
load r6, [r8]
mov r7, 4
add r6, r6, r7
add r8, r1, 12
store [r8], r6
add r8, r1, 12
load r6, [r8]
load r6, [r6]
add r8, r1, 11
store [r8], r6
# PC 2889  L325  let u = load(ctx + 7);
add r8, r1, 2
load r6, [r8]
mov r7, 7
add r6, r6, r7
add r8, r1, 14
store [r8], r6
add r8, r1, 14
load r6, [r8]
load r6, [r6]
add r8, r1, 13
store [r8], r6
# PC 2900  L326  let den = ctx + 14;
add r8, r1, 2
load r6, [r8]
mov r7, 14
add r6, r6, r7
add r8, r1, 15
store [r8], r6
# PC 2906  L327  let divisor = ctx + 19;
add r8, r1, 2
load r6, [r8]
mov r7, 19
add r6, r6, r7
add r8, r1, 16
store [r8], r6
# PC 2912  L328  let tmp = ctx + 24;
add r8, r1, 2
load r6, [r8]
mov r7, 24
add r6, r6, r7
add r8, r1, 17
store [r8], r6
# PC 2918  L329  let iter = ctx - 4 * d;
mov r6, 4
add r8, r1, 9
load r7, [r8]
mul r6, r6, r7
add r8, r1, 19
store [r8], r6
add r8, r1, 2
load r6, [r8]
add r8, r1, 19
load r7, [r8]
sub r6, r6, r7
add r8, r1, 18
store [r8], r6
# PC 2931  L330  let buf = ctx - d;
add r8, r1, 2
load r6, [r8]
add r8, r1, 9
load r7, [r8]
sub r6, r6, r7
add r8, r1, 20
store [r8], r6
# PC 2938  L331  let scale = 16 * power(width, 19 * u);
mov r6, 19
add r8, r1, 13
load r7, [r8]
mul r6, r6, r7
add r8, r1, 23
store [r8], r6
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 11
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 23
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 2957  call power
add r8, r1, 22
store [r8], r4
mov r6, 16
add r8, r1, 22
load r7, [r8]
mul r6, r6, r7
add r8, r1, 21
store [r8], r6
# PC 2966  L332  wide_linear(divisor, den, scale, den, 0);
sub r6, r2, r0
blt r6, 16, 1
store [r0], r1
add r8, r1, 16
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 15
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 21
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 15
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r6, 0
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 16
call r3, 639  # PC 2990  call wide_linear
add r8, r1, 24
store [r8], r4
# PC 2993  L333  let sum = 0;
mov r6, 0
add r8, r1, 25
store [r8], r6
# PC 2996  L334  let i = 0;
mov r6, 0
add r8, r1, 26
store [r8], r6
# PC 2999  L335  while (i < d)
add r8, r1, 26
load r6, [r8]
add r8, r1, 9
load r7, [r8]
blt r6, r7, 3005
jmp 3126
# PC 3005  L336  let v = sample_at(iter, draw, i, width, u, axis, delta);
sub r6, r2, r0
blt r6, 22, 1
store [r0], r1
add r8, r1, 18
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 26
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 11
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 13
load r6, [r8]
add r8, r0, 6
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 7
store [r8], r6
add r8, r1, 8
load r6, [r8]
add r8, r0, 8
store [r8], r6
mov r1, r0
add r0, r0, 22
call r3, 2399  # PC 3038  call sample_at
add r8, r1, 27
store [r8], r4
# PC 3041  L337  sum = sum + v * v;
add r8, r1, 27
load r6, [r8]
add r8, r1, 27
load r7, [r8]
mul r6, r6, r7
add r8, r1, 28
store [r8], r6
add r8, r1, 25
load r6, [r8]
add r8, r1, 28
load r7, [r8]
add r6, r6, r7
add r8, r1, 25
store [r8], r6
# PC 3055  L338  store(buf + i, objective_word(den, tmp, divisor, x, y, i, width, u, level, v, scale));
add r8, r1, 20
load r6, [r8]
add r8, r1, 26
load r7, [r8]
add r6, r6, r7
add r8, r1, 29
store [r8], r6
sub r6, r2, r0
blt r6, 26, 1
store [r0], r1
add r8, r1, 15
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 17
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 16
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 6
store [r8], r6
add r8, r1, 26
load r6, [r8]
add r8, r0, 7
store [r8], r6
add r8, r1, 11
load r6, [r8]
add r8, r0, 8
store [r8], r6
add r8, r1, 13
load r6, [r8]
add r8, r0, 9
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 10
store [r8], r6
add r8, r1, 27
load r6, [r8]
add r8, r0, 11
store [r8], r6
add r8, r1, 21
load r6, [r8]
add r8, r0, 12
store [r8], r6
mov r1, r0
add r0, r0, 26
call r3, 2523  # PC 3111  call objective_word
add r8, r1, 30
store [r8], r4
add r8, r1, 29
load r6, [r8]
add r8, r1, 30
load r7, [r8]
store [r6], r7
# PC 3119  L339  i = i + 1;
add r8, r1, 26
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 26
store [r8], r6
jmp 2999
# PC 3126  L341  return objective_reply(width, u, norm(buf), sum);
sub r6, r2, r0
blt r6, 3, 1
store [r0], r1
add r8, r1, 20
load r6, [r8]
add r8, r0, 2
store [r8], r6
mov r1, r0
add r0, r0, 3
call r3, 71  # PC 3135  call norm
add r8, r1, 32
store [r8], r4
sub r6, r2, r0
blt r6, 18, 1
store [r0], r1
add r8, r1, 11
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 13
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 32
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 25
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r1, r0
add r0, r0, 18
call r3, 2746  # PC 3159  call objective_reply
add r8, r1, 31
store [r8], r4
add r8, r1, 31
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# attempt  |  BuildQuery.ramlang L346
add r8, r1, 1  # PC 3170  fn attempt(ctx, x, y, level, draw)  frame 25
store [r8], r3
# PC 3172  L347  let d = load(ctx + 1);
add r8, r1, 2
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 8
store [r8], r6
add r8, r1, 8
load r6, [r8]
load r6, [r6]
add r8, r1, 7
store [r8], r6
# PC 3183  L348  let width = load(ctx + 4);
add r8, r1, 2
load r6, [r8]
mov r7, 4
add r6, r6, r7
add r8, r1, 10
store [r8], r6
add r8, r1, 10
load r6, [r8]
load r6, [r6]
add r8, r1, 9
store [r8], r6
# PC 3194  L349  let slopes = ctx - 2 * d;
mov r6, 2
add r8, r1, 7
load r7, [r8]
mul r6, r6, r7
add r8, r1, 12
store [r8], r6
add r8, r1, 2
load r6, [r8]
add r8, r1, 12
load r7, [r8]
sub r6, r6, r7
add r8, r1, 11
store [r8], r6
# PC 3207  L350  let center = evaluate_at(ctx, x, y, level, draw, d, 0);
sub r6, r2, r0
blt r6, 33, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r0, 6
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 7
store [r8], r6
mov r6, 0
add r8, r0, 8
store [r8], r6
mov r1, r0
add r0, r0, 33
call r3, 2865  # PC 3239  call evaluate_at
add r8, r1, 13
store [r8], r4
# PC 3242  L351  let ok = 1;
mov r6, 1
add r8, r1, 14
store [r8], r6
# PC 3245  L352  let i = 0;
mov r6, 0
add r8, r1, 15
store [r8], r6
# PC 3248  L353  while (i < d)
add r8, r1, 15
load r6, [r8]
add r8, r1, 7
load r7, [r8]
blt r6, r7, 3254
jmp 3399
# PC 3254  L354  let right = evaluate_at(ctx, x, y, level, draw, i, 16);
sub r6, r2, r0
blt r6, 33, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r0, 6
store [r8], r6
add r8, r1, 15
load r6, [r8]
add r8, r0, 7
store [r8], r6
mov r6, 16
add r8, r0, 8
store [r8], r6
mov r1, r0
add r0, r0, 33
call r3, 2865  # PC 3286  call evaluate_at
add r8, r1, 16
store [r8], r4
# PC 3289  L355  let left = evaluate_at(ctx, x, y, level, draw, i, 0 - 16);
mov r6, 0
mov r7, 16
sub r6, r6, r7
add r8, r1, 18
store [r8], r6
sub r6, r2, r0
blt r6, 33, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r0, 6
store [r8], r6
add r8, r1, 15
load r6, [r8]
add r8, r0, 7
store [r8], r6
add r8, r1, 18
load r6, [r8]
add r8, r0, 8
store [r8], r6
mov r1, r0
add r0, r0, 33
call r3, 2865  # PC 3327  call evaluate_at
add r8, r1, 17
store [r8], r4
# PC 3330  L356  let slope = right - center;
add r8, r1, 16
load r6, [r8]
add r8, r1, 13
load r7, [r8]
sub r6, r6, r7
add r8, r1, 19
store [r8], r6
# PC 3337  L357  store(slopes + i, slope);
add r8, r1, 11
load r6, [r8]
add r8, r1, 15
load r7, [r8]
add r6, r6, r7
add r8, r1, 20
store [r8], r6
add r8, r1, 20
load r6, [r8]
add r8, r1, 19
load r7, [r8]
store [r6], r7
# PC 3349  L358  ok = ok * nonnegative(width, 12 - (slope - (center - left)));
add r8, r1, 13
load r6, [r8]
add r8, r1, 17
load r7, [r8]
sub r6, r6, r7
add r8, r1, 24
store [r8], r6
add r8, r1, 19
load r6, [r8]
add r8, r1, 24
load r7, [r8]
sub r6, r6, r7
add r8, r1, 23
store [r8], r6
mov r6, 12
add r8, r1, 23
load r7, [r8]
sub r6, r6, r7
add r8, r1, 22
store [r8], r6
sub r6, r2, r0
blt r6, 6, 1
store [r0], r1
add r8, r1, 9
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 22
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 6
call r3, 2278  # PC 3382  call nonnegative
add r8, r1, 21
store [r8], r4
add r8, r1, 14
load r6, [r8]
add r8, r1, 21
load r7, [r8]
mul r6, r6, r7
add r8, r1, 14
store [r8], r6
# PC 3392  L359  i = i + 1;
add r8, r1, 15
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 15
store [r8], r6
jmp 3248
# PC 3399  L361  return ok;
add r8, r1, 14
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# retry  |  BuildQuery.ramlang L368
add r8, r1, 1  # PC 3407  fn retry(ctx, x, y, level, draw)  frame 13
store [r8], r3
# PC 3409  L369  let d = load(ctx + 1);
add r8, r1, 2
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 8
store [r8], r6
add r8, r1, 8
load r6, [r8]
load r6, [r6]
add r8, r1, 7
store [r8], r6
# PC 3420  L370  let remaining = 20 * load(ctx + 7);
add r8, r1, 2
load r6, [r8]
mov r7, 7
add r6, r6, r7
add r8, r1, 11
store [r8], r6
add r8, r1, 11
load r6, [r8]
load r6, [r6]
add r8, r1, 10
store [r8], r6
mov r6, 20
add r8, r1, 10
load r7, [r8]
mul r6, r6, r7
add r8, r1, 9
store [r8], r6
# PC 3437  L371  while (remaining != 0)
add r8, r1, 9
load r6, [r8]
mov r7, 0
bne r6, r7, 3442
jmp 3496
# PC 3442  L372  if (attempt(ctx, x, y, level, draw) == 1)
sub r6, r2, r0
blt r6, 25, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 25
call r3, 3170  # PC 3467  call attempt
add r8, r1, 12
store [r8], r4
add r8, r1, 12
load r6, [r8]
mov r7, 1
beq r6, r7, 3475
jmp 3482
# PC 3475  L373  return 1;
mov r4, 1
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
# PC 3482  L375  draw = draw + d;
add r8, r1, 6
load r6, [r8]
add r8, r1, 7
load r7, [r8]
add r6, r6, r7
add r8, r1, 6
store [r8], r6
# PC 3489  L376  remaining = remaining - 1;
add r8, r1, 9
load r6, [r8]
mov r7, 1
sub r6, r6, r7
add r8, r1, 9
store [r8], r6
jmp 3437
# PC 3496  L378  return 0;
mov r4, 0
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# clamp  |  BuildQuery.ramlang L382
add r8, r1, 1  # PC 3503  fn clamp(width, bound, value)  frame 10
store [r8], r3
# PC 3505  L383  if (nonnegative(width, value - bound) == 1)
add r8, r1, 4
load r6, [r8]
add r8, r1, 3
load r7, [r8]
sub r6, r6, r7
add r8, r1, 6
store [r8], r6
sub r6, r2, r0
blt r6, 6, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 6
call r3, 2278  # PC 3525  call nonnegative
add r8, r1, 5
store [r8], r4
add r8, r1, 5
load r6, [r8]
mov r7, 1
beq r6, r7, 3533
jmp 3541
# PC 3533  L384  return bound;
add r8, r1, 3
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
# PC 3541  L386  if (nonnegative(width, value + bound) == 1)
add r8, r1, 4
load r6, [r8]
add r8, r1, 3
load r7, [r8]
add r6, r6, r7
add r8, r1, 8
store [r8], r6
sub r6, r2, r0
blt r6, 6, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 8
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 6
call r3, 2278  # PC 3561  call nonnegative
add r8, r1, 7
store [r8], r4
add r8, r1, 7
load r6, [r8]
mov r7, 1
beq r6, r7, 3569
jmp 3577
# PC 3569  L387  return value;
add r8, r1, 4
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
# PC 3577  L389  return 0 - bound;
mov r6, 0
add r8, r1, 3
load r7, [r8]
sub r6, r6, r7
add r8, r1, 9
store [r8], r6
add r8, r1, 9
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# clear  |  BuildQuery.ramlang L393
add r8, r1, 1  # PC 3591  fn clear(ctx)  frame 12
store [r8], r3
# PC 3593  L394  let d = load(ctx + 1);
add r8, r1, 2
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 4
store [r8], r6
add r8, r1, 4
load r6, [r8]
load r6, [r6]
add r8, r1, 3
store [r8], r6
# PC 3604  L395  let iter = ctx - 4 * d;
mov r6, 4
add r8, r1, 3
load r7, [r8]
mul r6, r6, r7
add r8, r1, 6
store [r8], r6
add r8, r1, 2
load r6, [r8]
add r8, r1, 6
load r7, [r8]
sub r6, r6, r7
add r8, r1, 5
store [r8], r6
# PC 3617  L396  let acc = ctx - 3 * d;
mov r6, 3
add r8, r1, 3
load r7, [r8]
mul r6, r6, r7
add r8, r1, 8
store [r8], r6
add r8, r1, 2
load r6, [r8]
add r8, r1, 8
load r7, [r8]
sub r6, r6, r7
add r8, r1, 7
store [r8], r6
# PC 3630  L397  let i = 0;
mov r6, 0
add r8, r1, 9
store [r8], r6
# PC 3633  L398  while (i < d)
add r8, r1, 9
load r6, [r8]
add r8, r1, 3
load r7, [r8]
blt r6, r7, 3639
jmp 3668
# PC 3639  L399  store(acc + i, 0);
add r8, r1, 7
load r6, [r8]
add r8, r1, 9
load r7, [r8]
add r6, r6, r7
add r8, r1, 10
store [r8], r6
add r8, r1, 10
load r6, [r8]
mov r7, 0
store [r6], r7
# PC 3650  L400  store(iter + i, 0);
add r8, r1, 5
load r6, [r8]
add r8, r1, 9
load r7, [r8]
add r6, r6, r7
add r8, r1, 11
store [r8], r6
add r8, r1, 11
load r6, [r8]
mov r7, 0
store [r6], r7
# PC 3661  L401  i = i + 1;
add r8, r1, 9
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 9
store [r8], r6
jmp 3633
# PC 3668  L403  return 0;
mov r4, 0
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# advance  |  BuildQuery.ramlang L407
add r8, r1, 1  # PC 3675  fn advance(ctx)  frame 30
store [r8], r3
# PC 3677  L408  let d = load(ctx + 1);
add r8, r1, 2
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 4
store [r8], r6
add r8, r1, 4
load r6, [r8]
load r6, [r6]
add r8, r1, 3
store [r8], r6
# PC 3688  L409  let width = load(ctx + 4);
add r8, r1, 2
load r6, [r8]
mov r7, 4
add r6, r6, r7
add r8, r1, 6
store [r8], r6
add r8, r1, 6
load r6, [r8]
load r6, [r6]
add r8, r1, 5
store [r8], r6
# PC 3699  L410  let bound = 32 * power(width, 15 * load(ctx + 7));
add r8, r1, 2
load r6, [r8]
mov r7, 7
add r6, r6, r7
add r8, r1, 11
store [r8], r6
add r8, r1, 11
load r6, [r8]
load r6, [r6]
add r8, r1, 10
store [r8], r6
mov r6, 15
add r8, r1, 10
load r7, [r8]
mul r6, r6, r7
add r8, r1, 9
store [r8], r6
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 5
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 9
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 3729  call power
add r8, r1, 8
store [r8], r4
mov r6, 32
add r8, r1, 8
load r7, [r8]
mul r6, r6, r7
add r8, r1, 7
store [r8], r6
# PC 3738  L411  let iter = ctx - 4 * d;
mov r6, 4
add r8, r1, 3
load r7, [r8]
mul r6, r6, r7
add r8, r1, 13
store [r8], r6
add r8, r1, 2
load r6, [r8]
add r8, r1, 13
load r7, [r8]
sub r6, r6, r7
add r8, r1, 12
store [r8], r6
# PC 3751  L412  let acc = ctx - 3 * d;
mov r6, 3
add r8, r1, 3
load r7, [r8]
mul r6, r6, r7
add r8, r1, 15
store [r8], r6
add r8, r1, 2
load r6, [r8]
add r8, r1, 15
load r7, [r8]
sub r6, r6, r7
add r8, r1, 14
store [r8], r6
# PC 3764  L413  let slopes = ctx - 2 * d;
mov r6, 2
add r8, r1, 3
load r7, [r8]
mul r6, r6, r7
add r8, r1, 17
store [r8], r6
add r8, r1, 2
load r6, [r8]
add r8, r1, 17
load r7, [r8]
sub r6, r6, r7
add r8, r1, 16
store [r8], r6
# PC 3777  L414  let i = 0;
mov r6, 0
add r8, r1, 18
store [r8], r6
# PC 3780  L415  while (i < d)
add r8, r1, 18
load r6, [r8]
add r8, r1, 3
load r7, [r8]
blt r6, r7, 3786
jmp 3887
# PC 3786  L416  let value = load(iter + i);
add r8, r1, 12
load r6, [r8]
add r8, r1, 18
load r7, [r8]
add r6, r6, r7
add r8, r1, 20
store [r8], r6
add r8, r1, 20
load r6, [r8]
load r6, [r6]
add r8, r1, 19
store [r8], r6
# PC 3798  L417  store(acc + i, load(acc + i) + value);
add r8, r1, 14
load r6, [r8]
add r8, r1, 18
load r7, [r8]
add r6, r6, r7
add r8, r1, 21
store [r8], r6
add r8, r1, 14
load r6, [r8]
add r8, r1, 18
load r7, [r8]
add r6, r6, r7
add r8, r1, 24
store [r8], r6
add r8, r1, 24
load r6, [r8]
load r6, [r6]
add r8, r1, 23
store [r8], r6
add r8, r1, 23
load r6, [r8]
add r8, r1, 19
load r7, [r8]
add r6, r6, r7
add r8, r1, 22
store [r8], r6
add r8, r1, 21
load r6, [r8]
add r8, r1, 22
load r7, [r8]
store [r6], r7
# PC 3829  L418  store(iter + i, clamp(width, bound, value - load(slopes + i)));
add r8, r1, 12
load r6, [r8]
add r8, r1, 18
load r7, [r8]
add r6, r6, r7
add r8, r1, 25
store [r8], r6
add r8, r1, 16
load r6, [r8]
add r8, r1, 18
load r7, [r8]
add r6, r6, r7
add r8, r1, 29
store [r8], r6
add r8, r1, 29
load r6, [r8]
load r6, [r6]
add r8, r1, 28
store [r8], r6
add r8, r1, 19
load r6, [r8]
add r8, r1, 28
load r7, [r8]
sub r6, r6, r7
add r8, r1, 27
store [r8], r6
sub r6, r2, r0
blt r6, 10, 1
store [r0], r1
add r8, r1, 5
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 27
load r6, [r8]
add r8, r0, 4
store [r8], r6
mov r1, r0
add r0, r0, 10
call r3, 3503  # PC 3872  call clamp
add r8, r1, 26
store [r8], r4
add r8, r1, 25
load r6, [r8]
add r8, r1, 26
load r7, [r8]
store [r6], r7
# PC 3880  L419  i = i + 1;
add r8, r1, 18
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 18
store [r8], r6
jmp 3780
# PC 3887  L421  return 0;
mov r4, 0
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# solve  |  BuildQuery.ramlang L426
add r8, r1, 1  # PC 3894  fn solve(ctx, x, y, level, tape, rounds, stride)  frame 12
store [r8], r3
# PC 3896  L427  clear(ctx);
sub r6, r2, r0
blt r6, 12, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
mov r1, r0
add r0, r0, 12
call r3, 3591  # PC 3905  call clear
add r8, r1, 9
store [r8], r4
# PC 3908  L428  while (rounds != 0)
add r8, r1, 7
load r6, [r8]
mov r7, 0
bne r6, r7, 3913
jmp 3979
# PC 3913  L429  if (retry(ctx, x, y, level, tape) == 0)
sub r6, r2, r0
blt r6, 13, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 13
call r3, 3407  # PC 3938  call retry
add r8, r1, 10
store [r8], r4
add r8, r1, 10
load r6, [r8]
mov r7, 0
beq r6, r7, 3946
jmp 3953
# PC 3946  L430  return 0;
mov r4, 0
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
# PC 3953  L432  advance(ctx);
sub r6, r2, r0
blt r6, 30, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
mov r1, r0
add r0, r0, 30
call r3, 3675  # PC 3962  call advance
add r8, r1, 11
store [r8], r4
# PC 3965  L433  tape = tape + stride;
add r8, r1, 6
load r6, [r8]
add r8, r1, 8
load r7, [r8]
add r6, r6, r7
add r8, r1, 6
store [r8], r6
# PC 3972  L434  rounds = rounds - 1;
add r8, r1, 7
load r6, [r8]
mov r7, 1
sub r6, r6, r7
add r8, r1, 7
store [r8], r6
jmp 3908
# PC 3979  L436  return 1;
mov r4, 1
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# mark  |  BuildQuery.ramlang L440
add r8, r1, 1  # PC 3986  fn mark(width, bins, square, value, threshold)  frame 20
store [r8], r3
# PC 3988  L441  let magnitude = value;
add r8, r1, 5
load r6, [r8]
add r8, r1, 7
store [r8], r6
# PC 3992  L442  if (nonnegative(width, value) == 0)
sub r6, r2, r0
blt r6, 6, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 6
call r3, 2278  # PC 4005  call nonnegative
add r8, r1, 8
store [r8], r4
add r8, r1, 8
load r6, [r8]
mov r7, 0
beq r6, r7, 4013
jmp 4019
# PC 4013  L443  magnitude = 0 - value;
mov r6, 0
add r8, r1, 5
load r7, [r8]
sub r6, r6, r7
add r8, r1, 7
store [r8], r6
# PC 4019  L445  let offset = 8 * square;
mov r6, 8
add r8, r1, 4
load r7, [r8]
mul r6, r6, r7
add r8, r1, 9
store [r8], r6
# PC 4025  L446  let lhs = bins * (value * magnitude + offset) + offset;
add r8, r1, 5
load r6, [r8]
add r8, r1, 7
load r7, [r8]
mul r6, r6, r7
add r8, r1, 13
store [r8], r6
add r8, r1, 13
load r6, [r8]
add r8, r1, 9
load r7, [r8]
add r6, r6, r7
add r8, r1, 12
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r1, 12
load r7, [r8]
mul r6, r6, r7
add r8, r1, 11
store [r8], r6
add r8, r1, 11
load r6, [r8]
add r8, r1, 9
load r7, [r8]
add r6, r6, r7
add r8, r1, 10
store [r8], r6
# PC 4053  L447  let rhs = (threshold + 1) * (16 * square);
add r8, r1, 6
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 15
store [r8], r6
mov r6, 16
add r8, r1, 4
load r7, [r8]
mul r6, r6, r7
add r8, r1, 16
store [r8], r6
add r8, r1, 15
load r6, [r8]
add r8, r1, 16
load r7, [r8]
mul r6, r6, r7
add r8, r1, 14
store [r8], r6
# PC 4072  L448  if (nonnegative(width, lhs - rhs) == 1)
add r8, r1, 10
load r6, [r8]
add r8, r1, 14
load r7, [r8]
sub r6, r6, r7
add r8, r1, 18
store [r8], r6
sub r6, r2, r0
blt r6, 6, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 18
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 6
call r3, 2278  # PC 4092  call nonnegative
add r8, r1, 17
store [r8], r4
add r8, r1, 17
load r6, [r8]
mov r7, 1
beq r6, r7, 4100
jmp 4113
# PC 4100  L449  return 0 - 1;
mov r6, 0
mov r7, 1
sub r6, r6, r7
add r8, r1, 19
store [r8], r6
add r8, r1, 19
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
# PC 4113  L451  return 1;
mov r4, 1
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# marks  |  BuildQuery.ramlang L456
add r8, r1, 1  # PC 4120  fn marks(ctx, thresholds, use_acc)  frame 28
store [r8], r3
# PC 4122  L457  let d = load(ctx + 1);
add r8, r1, 2
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 6
store [r8], r6
add r8, r1, 6
load r6, [r8]
load r6, [r6]
add r8, r1, 5
store [r8], r6
# PC 4133  L458  let width = load(ctx + 4);
add r8, r1, 2
load r6, [r8]
mov r7, 4
add r6, r6, r7
add r8, r1, 8
store [r8], r6
add r8, r1, 8
load r6, [r8]
load r6, [r6]
add r8, r1, 7
store [r8], r6
# PC 4144  L459  let u = load(ctx + 7);
add r8, r1, 2
load r6, [r8]
mov r7, 7
add r6, r6, r7
add r8, r1, 10
store [r8], r6
add r8, r1, 10
load r6, [r8]
load r6, [r6]
add r8, r1, 9
store [r8], r6
# PC 4155  L460  let acc = ctx - 3 * d;
mov r6, 3
add r8, r1, 5
load r7, [r8]
mul r6, r6, r7
add r8, r1, 12
store [r8], r6
add r8, r1, 2
load r6, [r8]
add r8, r1, 12
load r7, [r8]
sub r6, r6, r7
add r8, r1, 11
store [r8], r6
# PC 4168  L461  let bins = power(width, 4 * u);
mov r6, 4
add r8, r1, 9
load r7, [r8]
mul r6, r6, r7
add r8, r1, 14
store [r8], r6
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 7
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 14
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 4187  call power
add r8, r1, 13
store [r8], r4
# PC 4190  L462  let q = 16 * power(width, 29 * u);
mov r6, 29
add r8, r1, 9
load r7, [r8]
mul r6, r6, r7
add r8, r1, 17
store [r8], r6
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 7
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 17
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 4209  call power
add r8, r1, 16
store [r8], r4
mov r6, 16
add r8, r1, 16
load r7, [r8]
mul r6, r6, r7
add r8, r1, 15
store [r8], r6
# PC 4218  L463  let parity = 1;
mov r6, 1
add r8, r1, 18
store [r8], r6
# PC 4221  L464  let i = 0;
mov r6, 0
add r8, r1, 19
store [r8], r6
# PC 4224  L465  while (i < d)
add r8, r1, 19
load r6, [r8]
add r8, r1, 5
load r7, [r8]
blt r6, r7, 4230
jmp 4317
# PC 4230  L466  let value = use_acc * load(acc + i);
add r8, r1, 11
load r6, [r8]
add r8, r1, 19
load r7, [r8]
add r6, r6, r7
add r8, r1, 22
store [r8], r6
add r8, r1, 22
load r6, [r8]
load r6, [r6]
add r8, r1, 21
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r1, 21
load r7, [r8]
mul r6, r6, r7
add r8, r1, 20
store [r8], r6
# PC 4249  L467  let cut = load(thresholds + i) % bins;
add r8, r1, 3
load r6, [r8]
add r8, r1, 19
load r7, [r8]
add r6, r6, r7
add r8, r1, 25
store [r8], r6
add r8, r1, 25
load r6, [r8]
load r6, [r6]
add r8, r1, 24
store [r8], r6
add r8, r1, 24
load r6, [r8]
add r8, r1, 13
load r7, [r8]
mod r6, r6, r7
add r8, r1, 23
store [r8], r6
# PC 4268  L468  parity = parity * mark(width, bins, q * q, value, cut);
add r8, r1, 15
load r6, [r8]
add r8, r1, 15
load r7, [r8]
mul r6, r6, r7
add r8, r1, 27
store [r8], r6
sub r6, r2, r0
blt r6, 20, 1
store [r0], r1
add r8, r1, 7
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 13
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 27
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 20
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 23
load r6, [r8]
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 20
call r3, 3986  # PC 4300  call mark
add r8, r1, 26
store [r8], r4
add r8, r1, 18
load r6, [r8]
add r8, r1, 26
load r7, [r8]
mul r6, r6, r7
add r8, r1, 18
store [r8], r6
# PC 4310  L469  i = i + 1;
add r8, r1, 19
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 19
store [r8], r6
jmp 4224
# PC 4317  L471  return parity;
add r8, r1, 18
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# paint  |  BuildQuery.ramlang L477
add r8, r1, 1  # PC 4325  fn paint(ctx, x, y, seed)  frame 34
store [r8], r3
# PC 4327  L478  normalize(ctx, x, y);
sub r6, r2, r0
blt r6, 10, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 4
store [r8], r6
mov r1, r0
add r0, r0, 10
call r3, 2207  # PC 4344  call normalize
add r8, r1, 6
store [r8], r4
# PC 4347  L479  let d = load(ctx + 1);
add r8, r1, 2
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 8
store [r8], r6
add r8, r1, 8
load r6, [r8]
load r6, [r6]
add r8, r1, 7
store [r8], r6
# PC 4358  L480  let width = load(ctx + 4);
add r8, r1, 2
load r6, [r8]
mov r7, 4
add r6, r6, r7
add r8, r1, 10
store [r8], r6
add r8, r1, 10
load r6, [r8]
load r6, [r6]
add r8, r1, 9
store [r8], r6
# PC 4369  L481  let levels = load(ctx + 6);
add r8, r1, 2
load r6, [r8]
mov r7, 6
add r6, r6, r7
add r8, r1, 12
store [r8], r6
add r8, r1, 12
load r6, [r8]
load r6, [r6]
add r8, r1, 11
store [r8], r6
# PC 4380  L482  let u = load(ctx + 7);
add r8, r1, 2
load r6, [r8]
mov r7, 7
add r6, r6, r7
add r8, r1, 14
store [r8], r6
add r8, r1, 14
load r6, [r8]
load r6, [r6]
add r8, r1, 13
store [r8], r6
# PC 4391  L483  let rounds = power(width, 14 * u);
mov r6, 14
add r8, r1, 13
load r7, [r8]
mul r6, r6, r7
add r8, r1, 16
store [r8], r6
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 9
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 16
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 4410  call power
add r8, r1, 15
store [r8], r4
# PC 4413  L484  let stride = 20 * u * d;
mov r6, 20
add r8, r1, 13
load r7, [r8]
mul r6, r6, r7
add r8, r1, 18
store [r8], r6
add r8, r1, 18
load r6, [r8]
add r8, r1, 7
load r7, [r8]
mul r6, r6, r7
add r8, r1, 17
store [r8], r6
# PC 4426  L485  let span = rounds * stride;
add r8, r1, 15
load r6, [r8]
add r8, r1, 17
load r7, [r8]
mul r6, r6, r7
add r8, r1, 19
store [r8], r6
# PC 4433  L486  let thresholds = seed + levels * span;
add r8, r1, 11
load r6, [r8]
add r8, r1, 19
load r7, [r8]
mul r6, r6, r7
add r8, r1, 21
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r1, 21
load r7, [r8]
add r6, r6, r7
add r8, r1, 20
store [r8], r6
# PC 4447  L487  let parity = 1;
mov r6, 1
add r8, r1, 22
store [r8], r6
# PC 4450  L488  let fallback = 1;
mov r6, 1
add r8, r1, 23
store [r8], r6
# PC 4453  L489  let ok = 1;
mov r6, 1
add r8, r1, 24
store [r8], r6
# PC 4456  L490  let level = 0;
mov r6, 0
add r8, r1, 25
store [r8], r6
# PC 4459  L491  while (level < levels)
add r8, r1, 25
load r6, [r8]
add r8, r1, 11
load r7, [r8]
blt r6, r7, 4465
jmp 4596
# PC 4465  L492  let solved = solve(ctx, x, y, level, seed + span * level, rounds, stride);
add r8, r1, 19
load r6, [r8]
add r8, r1, 25
load r7, [r8]
mul r6, r6, r7
add r8, r1, 28
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r1, 28
load r7, [r8]
add r6, r6, r7
add r8, r1, 27
store [r8], r6
sub r6, r2, r0
blt r6, 12, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 25
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 27
load r6, [r8]
add r8, r0, 6
store [r8], r6
add r8, r1, 15
load r6, [r8]
add r8, r0, 7
store [r8], r6
add r8, r1, 17
load r6, [r8]
add r8, r0, 8
store [r8], r6
mov r1, r0
add r0, r0, 12
call r3, 3894  # PC 4512  call solve
add r8, r1, 26
store [r8], r4
# PC 4515  L493  let cuts = thresholds + d * level;
add r8, r1, 7
load r6, [r8]
add r8, r1, 25
load r7, [r8]
mul r6, r6, r7
add r8, r1, 30
store [r8], r6
add r8, r1, 20
load r6, [r8]
add r8, r1, 30
load r7, [r8]
add r6, r6, r7
add r8, r1, 29
store [r8], r6
# PC 4529  L494  parity = parity * marks(ctx, cuts, solved);
sub r6, r2, r0
blt r6, 28, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 29
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 26
load r6, [r8]
add r8, r0, 4
store [r8], r6
mov r1, r0
add r0, r0, 28
call r3, 4120  # PC 4546  call marks
add r8, r1, 31
store [r8], r4
add r8, r1, 22
load r6, [r8]
add r8, r1, 31
load r7, [r8]
mul r6, r6, r7
add r8, r1, 22
store [r8], r6
# PC 4556  L495  fallback = fallback * marks(ctx, cuts, 0);
sub r6, r2, r0
blt r6, 28, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 29
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r6, 0
add r8, r0, 4
store [r8], r6
mov r1, r0
add r0, r0, 28
call r3, 4120  # PC 4572  call marks
add r8, r1, 32
store [r8], r4
add r8, r1, 23
load r6, [r8]
add r8, r1, 32
load r7, [r8]
mul r6, r6, r7
add r8, r1, 23
store [r8], r6
# PC 4582  L496  ok = ok * solved;
add r8, r1, 24
load r6, [r8]
add r8, r1, 26
load r7, [r8]
mul r6, r6, r7
add r8, r1, 24
store [r8], r6
# PC 4589  L497  level = level + 1;
add r8, r1, 25
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 25
store [r8], r6
jmp 4459
# PC 4596  L499  if (ok == 0)
add r8, r1, 24
load r6, [r8]
mov r7, 0
beq r6, r7, 4601
jmp 4605
# PC 4601  L500  parity = fallback;
add r8, r1, 23
load r6, [r8]
add r8, r1, 22
store [r8], r6
# PC 4605  L502  return nonnegative(width, parity);
sub r6, r2, r0
blt r6, 6, 1
store [r0], r1
add r8, r1, 9
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 22
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 6
call r3, 2278  # PC 4618  call nonnegative
add r8, r1, 33
store [r8], r4
add r8, r1, 33
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# Build routines
# --------------

# classify  |  BuildQuery.ramlang L510
add r8, r1, 1  # PC 4629  fn classify(ctx, id, anchor, node, cut)  frame 15
store [r8], r3
# PC 4631  L511  let size = 4 * load(ctx + 1);
add r8, r1, 2
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 9
store [r8], r6
add r8, r1, 9
load r6, [r8]
load r6, [r6]
add r8, r1, 8
store [r8], r6
mov r6, 4
add r8, r1, 8
load r7, [r8]
mul r6, r6, r7
add r8, r1, 7
store [r8], r6
# PC 4648  L512  let point = size * id;
add r8, r1, 7
load r6, [r8]
add r8, r1, 3
load r7, [r8]
mul r6, r6, r7
add r8, r1, 10
store [r8], r6
# PC 4655  L513  let center = size * anchor;
add r8, r1, 7
load r6, [r8]
add r8, r1, 4
load r7, [r8]
mul r6, r6, r7
add r8, r1, 11
store [r8], r6
# PC 4662  L514  if (cut == 1)
add r8, r1, 6
load r6, [r8]
mov r7, 1
beq r6, r7, 4667
jmp 4705
# PC 4667  L515  return paint(ctx, point, center, node + 3);
add r8, r1, 5
load r6, [r8]
mov r7, 3
add r6, r6, r7
add r8, r1, 13
store [r8], r6
sub r6, r2, r0
blt r6, 34, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 10
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 11
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 13
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r1, r0
add r0, r0, 34
call r3, 4325  # PC 4694  call paint
add r8, r1, 12
store [r8], r4
add r8, r1, 12
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
# PC 4705  L517  return check(ctx, point, center, 3);
sub r6, r2, r0
blt r6, 12, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 10
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 11
load r6, [r8]
add r8, r0, 4
store [r8], r6
mov r6, 3
add r8, r0, 5
store [r8], r6
mov r1, r0
add r0, r0, 12
call r3, 2110  # PC 4725  call check
add r8, r1, 14
store [r8], r4
add r8, r1, 14
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# collect_ids  |  BuildQuery.ramlang L521
add r8, r1, 1  # PC 4736  fn collect_ids(ctx, src, len, dst, anchor, node, cut, side)  frame 14
store [r8], r3
# PC 4738  L522  let count = 0;
mov r6, 0
add r8, r1, 10
store [r8], r6
# PC 4741  L523  while (len != 0)
add r8, r1, 4
load r6, [r8]
mov r7, 0
bne r6, r7, 4746
jmp 4816
# PC 4746  L524  let id = load(src);
add r8, r1, 3
load r6, [r8]
load r6, [r6]
add r8, r1, 11
store [r8], r6
# PC 4751  L525  if (classify(ctx, id, anchor, node, cut) == side)
sub r6, r2, r0
blt r6, 15, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 11
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 8
load r6, [r8]
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 15
call r3, 4629  # PC 4776  call classify
add r8, r1, 12
store [r8], r4
add r8, r1, 12
load r6, [r8]
add r8, r1, 9
load r7, [r8]
beq r6, r7, 4785
jmp 4803
# PC 4785  L526  store(dst + count, id);
add r8, r1, 5
load r6, [r8]
add r8, r1, 10
load r7, [r8]
add r6, r6, r7
add r8, r1, 13
store [r8], r6
add r8, r1, 13
load r6, [r8]
add r8, r1, 11
load r7, [r8]
store [r6], r7
# PC 4797  L527  count = count + 1;
add r8, r1, 10
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 10
store [r8], r6
# PC 4803  L529  src = src + 1;
add r8, r1, 3
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 3
store [r8], r6
# PC 4809  L530  len = len - 1;
add r8, r1, 4
load r6, [r8]
mov r7, 1
sub r6, r6, r7
add r8, r1, 4
store [r8], r6
jmp 4741
# PC 4816  L532  return count;
add r8, r1, 10
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# balanced  |  BuildQuery.ramlang L536
add r8, r1, 1  # PC 4824  fn balanced(len, left, right)  frame 8
store [r8], r3
# PC 4826  L537  let limit = 4095 * len;
mov r6, 4095
add r8, r1, 2
load r7, [r8]
mul r6, r6, r7
add r8, r1, 5
store [r8], r6
# PC 4832  L538  if (4096 * left <= limit)
mov r6, 4096
add r8, r1, 3
load r7, [r8]
mul r6, r6, r7
add r8, r1, 6
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r1, 5
load r7, [r8]
ble r6, r7, 4844
jmp 4863
# PC 4844  L539  if (4096 * right <= limit)
mov r6, 4096
add r8, r1, 4
load r7, [r8]
mul r6, r6, r7
add r8, r1, 7
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r1, 5
load r7, [r8]
ble r6, r7, 4856
jmp 4863
# PC 4856  L540  return 3;
mov r4, 3
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
# PC 4863  L543  return 0;
mov r4, 0
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# choose  |  BuildQuery.ramlang L549
add r8, r1, 1  # PC 4870  fn choose(ctx, src, len, dst, anchor, node)  frame 15
store [r8], r3
# PC 4872  L550  let left = collect_ids(ctx, src, len, dst, anchor, node, 0, 0);
sub r6, r2, r0
blt r6, 14, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r0, 6
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 7
store [r8], r6
mov r6, 0
add r8, r0, 8
store [r8], r6
mov r6, 0
add r8, r0, 9
store [r8], r6
mov r1, r0
add r0, r0, 14
call r3, 4736  # PC 4907  call collect_ids
add r8, r1, 8
store [r8], r4
# PC 4910  L551  if (2 * left <= len)
mov r6, 2
add r8, r1, 8
load r7, [r8]
mul r6, r6, r7
add r8, r1, 9
store [r8], r6
add r8, r1, 9
load r6, [r8]
add r8, r1, 4
load r7, [r8]
ble r6, r7, 4922
jmp 4944
# PC 4922  L552  store(node, left);
add r8, r1, 7
load r6, [r8]
add r8, r1, 8
load r7, [r8]
store [r6], r7
# PC 4927  L553  store(node + 1, 0);
add r8, r1, 7
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 10
store [r8], r6
add r8, r1, 10
load r6, [r8]
mov r7, 0
store [r6], r7
# PC 4937  L554  return 2;
mov r4, 2
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
# PC 4944  L556  left = collect_ids(ctx, src, len, dst, anchor, node, 1, 0);
sub r6, r2, r0
blt r6, 14, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r0, 6
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 7
store [r8], r6
mov r6, 1
add r8, r0, 8
store [r8], r6
mov r6, 0
add r8, r0, 9
store [r8], r6
mov r1, r0
add r0, r0, 14
call r3, 4736  # PC 4979  call collect_ids
add r8, r1, 8
store [r8], r4
# PC 4982  L557  let right = collect_ids(ctx, src, len, dst + left, anchor, node, 1, 1);
add r8, r1, 5
load r6, [r8]
add r8, r1, 8
load r7, [r8]
add r6, r6, r7
add r8, r1, 12
store [r8], r6
sub r6, r2, r0
blt r6, 14, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 12
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r0, 6
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 7
store [r8], r6
mov r6, 1
add r8, r0, 8
store [r8], r6
mov r6, 1
add r8, r0, 9
store [r8], r6
mov r1, r0
add r0, r0, 14
call r3, 4736  # PC 5024  call collect_ids
add r8, r1, 11
store [r8], r4
# PC 5027  L558  store(node, left);
add r8, r1, 7
load r6, [r8]
add r8, r1, 8
load r7, [r8]
store [r6], r7
# PC 5032  L559  store(node + 1, right);
add r8, r1, 7
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 13
store [r8], r6
add r8, r1, 13
load r6, [r8]
add r8, r1, 11
load r7, [r8]
store [r6], r7
# PC 5043  L560  return balanced(len, left, right);
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 4
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 8
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 11
load r6, [r8]
add r8, r0, 4
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 4824  # PC 5060  call balanced
add r8, r1, 14
store [r8], r4
add r8, r1, 14
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# copy_seed  |  BuildQuery.ramlang L567
add r8, r1, 1  # PC 5071  fn copy_seed(dst, src, len)  frame 9
store [r8], r3
# PC 5073  L568  let i = 0;
mov r6, 0
add r8, r1, 5
store [r8], r6
# PC 5076  L569  while (i < len)
add r8, r1, 5
load r6, [r8]
add r8, r1, 4
load r7, [r8]
blt r6, r7, 5082
jmp 5113
# PC 5082  L570  store(dst + i, random(src + i));
add r8, r1, 2
load r6, [r8]
add r8, r1, 5
load r7, [r8]
add r6, r6, r7
add r8, r1, 6
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r1, 5
load r7, [r8]
add r6, r6, r7
add r8, r1, 8
store [r8], r6
add r8, r1, 8
load r6, [r8]
rload r6, [r6]
add r8, r1, 7
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r1, 7
load r7, [r8]
store [r6], r7
# PC 5106  L571  i = i + 1;
add r8, r1, 5
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 5
store [r8], r6
jmp 5076
# PC 5113  L573  return 0;
mov r4, 0
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# draw  |  BuildQuery.ramlang L578
add r8, r1, 1  # PC 5120  fn draw(ctx, src, len, dst, node, cursor, range)  frame 20
store [r8], r3
# PC 5122  L579  let index = random(cursor) % range;
add r8, r1, 7
load r6, [r8]
rload r6, [r6]
add r8, r1, 10
store [r8], r6
add r8, r1, 10
load r6, [r8]
add r8, r1, 8
load r7, [r8]
mod r6, r6, r7
add r8, r1, 9
store [r8], r6
# PC 5134  L580  if (index < len)
add r8, r1, 9
load r6, [r8]
add r8, r1, 4
load r7, [r8]
blt r6, r7, 5140
jmp 5246
# PC 5140  L581  let anchor = load(src + index);
add r8, r1, 3
load r6, [r8]
add r8, r1, 9
load r7, [r8]
add r6, r6, r7
add r8, r1, 12
store [r8], r6
add r8, r1, 12
load r6, [r8]
load r6, [r6]
add r8, r1, 11
store [r8], r6
# PC 5152  L582  copy_seed(node + 3, cursor + 1, load(ctx + 11));
add r8, r1, 6
load r6, [r8]
mov r7, 3
add r6, r6, r7
add r8, r1, 14
store [r8], r6
add r8, r1, 7
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 15
store [r8], r6
add r8, r1, 2
load r6, [r8]
mov r7, 11
add r6, r6, r7
add r8, r1, 17
store [r8], r6
add r8, r1, 17
load r6, [r8]
load r6, [r6]
add r8, r1, 16
store [r8], r6
sub r6, r2, r0
blt r6, 9, 1
store [r0], r1
add r8, r1, 14
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 15
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 16
load r6, [r8]
add r8, r0, 4
store [r8], r6
mov r1, r0
add r0, r0, 9
call r3, 5071  # PC 5192  call copy_seed
add r8, r1, 13
store [r8], r4
# PC 5195  L583  let tag = choose(ctx, src, len, dst, anchor, node);
sub r6, r2, r0
blt r6, 15, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 11
load r6, [r8]
add r8, r0, 6
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r0, 7
store [r8], r6
mov r1, r0
add r0, r0, 15
call r3, 4870  # PC 5224  call choose
add r8, r1, 18
store [r8], r4
# PC 5227  L584  store(node + 2, anchor);
add r8, r1, 6
load r6, [r8]
mov r7, 2
add r6, r6, r7
add r8, r1, 19
store [r8], r6
add r8, r1, 19
load r6, [r8]
add r8, r1, 11
load r7, [r8]
store [r6], r7
# PC 5238  L585  return tag;
add r8, r1, 18
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
# PC 5246  L587  return 0;
mov r4, 0
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# sample_node  |  BuildQuery.ramlang L592
add r8, r1, 1  # PC 5253  fn sample_node(ctx, src, len, dst, node, cursor)  frame 19
store [r8], r3
# PC 5255  L593  let range = power(load(ctx + 4), count_digits(len - 1, 1));
add r8, r1, 2
load r6, [r8]
mov r7, 4
add r6, r6, r7
add r8, r1, 10
store [r8], r6
add r8, r1, 10
load r6, [r8]
load r6, [r6]
add r8, r1, 9
store [r8], r6
add r8, r1, 4
load r6, [r8]
mov r7, 1
sub r6, r6, r7
add r8, r1, 12
store [r8], r6
sub r6, r2, r0
blt r6, 5, 1
store [r0], r1
add r8, r1, 12
load r6, [r8]
add r8, r0, 2
store [r8], r6
mov r6, 1
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 5
call r3, 85  # PC 5284  call count_digits
add r8, r1, 11
store [r8], r4
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 9
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 11
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 5300  call power
add r8, r1, 8
store [r8], r4
# PC 5303  L594  let n = load(ctx + 10);
add r8, r1, 2
load r6, [r8]
mov r7, 10
add r6, r6, r7
add r8, r1, 14
store [r8], r6
add r8, r1, 14
load r6, [r8]
load r6, [r6]
add r8, r1, 13
store [r8], r6
# PC 5314  L595  let step = 1 + load(ctx + 11);
add r8, r1, 2
load r6, [r8]
mov r7, 11
add r6, r6, r7
add r8, r1, 17
store [r8], r6
add r8, r1, 17
load r6, [r8]
load r6, [r6]
add r8, r1, 16
store [r8], r6
mov r6, 1
add r8, r1, 16
load r7, [r8]
add r6, r6, r7
add r8, r1, 15
store [r8], r6
# PC 5331  L596  while (n != 0)
add r8, r1, 13
load r6, [r8]
mov r7, 0
bne r6, r7, 5336
jmp 5399
# PC 5336  L597  let tag = draw(ctx, src, len, dst, node, cursor, range);
sub r6, r2, r0
blt r6, 20, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r0, 6
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 7
store [r8], r6
add r8, r1, 8
load r6, [r8]
add r8, r0, 8
store [r8], r6
mov r1, r0
add r0, r0, 20
call r3, 5120  # PC 5369  call draw
add r8, r1, 18
store [r8], r4
# PC 5372  L598  if (tag != 0)
add r8, r1, 18
load r6, [r8]
mov r7, 0
bne r6, r7, 5377
jmp 5385
# PC 5377  L599  return tag;
add r8, r1, 18
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
# PC 5385  L601  cursor = cursor + step;
add r8, r1, 7
load r6, [r8]
add r8, r1, 15
load r7, [r8]
add r6, r6, r7
add r8, r1, 7
store [r8], r6
# PC 5392  L602  n = n - 1;
add r8, r1, 13
load r6, [r8]
mov r7, 1
sub r6, r6, r7
add r8, r1, 13
store [r8], r6
jmp 5331
# PC 5399  L604  return 0;
mov r4, 0
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# enqueue  |  BuildQuery.ramlang L612
add r8, r1, 1  # PC 5406  fn enqueue(node, src, dst, len, cursor, next)  frame 12
store [r8], r3
# PC 5408  L613  store(node, src);
add r8, r1, 2
load r6, [r8]
add r8, r1, 3
load r7, [r8]
store [r6], r7
# PC 5413  L614  store(node + 1, dst);
add r8, r1, 2
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 8
store [r8], r6
add r8, r1, 8
load r6, [r8]
add r8, r1, 4
load r7, [r8]
store [r6], r7
# PC 5424  L615  store(node + 2, len);
add r8, r1, 2
load r6, [r8]
mov r7, 2
add r6, r6, r7
add r8, r1, 9
store [r8], r6
add r8, r1, 9
load r6, [r8]
add r8, r1, 5
load r7, [r8]
store [r6], r7
# PC 5435  L616  store(node + 3, cursor);
add r8, r1, 2
load r6, [r8]
mov r7, 3
add r6, r6, r7
add r8, r1, 10
store [r8], r6
add r8, r1, 10
load r6, [r8]
add r8, r1, 6
load r7, [r8]
store [r6], r7
# PC 5446  L617  store(node + 4, next);
add r8, r1, 2
load r6, [r8]
mov r7, 4
add r6, r6, r7
add r8, r1, 11
store [r8], r6
add r8, r1, 11
load r6, [r8]
add r8, r1, 7
load r7, [r8]
store [r6], r7
# PC 5457  L618  return node;
add r8, r1, 2
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# quota  |  BuildQuery.ramlang L622
add r8, r1, 1  # PC 5465  fn quota(len)  frame 5
store [r8], r3
# PC 5467  L623  if (len == 0)
add r8, r1, 2
load r6, [r8]
mov r7, 0
beq r6, r7, 5472
jmp 5479
# PC 5472  L624  return 1;
mov r4, 1
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
# PC 5479  L626  return 4 * len - 1;
mov r6, 4
add r8, r1, 2
load r7, [r8]
mul r6, r6, r7
add r8, r1, 4
store [r8], r6
add r8, r1, 4
load r6, [r8]
mov r7, 1
sub r6, r6, r7
add r8, r1, 3
store [r8], r6
add r8, r1, 3
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# fork  |  BuildQuery.ramlang L633
add r8, r1, 1  # PC 5499  fn fork(ctx, node, src, dst, cursor, next, tag)  frame 32
store [r8], r3
# PC 5501  L634  let x = load(node);
add r8, r1, 3
load r6, [r8]
load r6, [r6]
add r8, r1, 9
store [r8], r6
# PC 5506  L635  let y = load(node + 1);
add r8, r1, 3
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 11
store [r8], r6
add r8, r1, 11
load r6, [r8]
load r6, [r6]
add r8, r1, 10
store [r8], r6
# PC 5517  L636  let anchor = load(node + 2);
add r8, r1, 3
load r6, [r8]
mov r7, 2
add r6, r6, r7
add r8, r1, 13
store [r8], r6
add r8, r1, 13
load r6, [r8]
load r6, [r6]
add r8, r1, 12
store [r8], r6
# PC 5528  L637  let sample = load(ctx + 11);
add r8, r1, 2
load r6, [r8]
mov r7, 11
add r6, r6, r7
add r8, r1, 15
store [r8], r6
add r8, r1, 15
load r6, [r8]
load r6, [r6]
add r8, r1, 14
store [r8], r6
# PC 5539  L638  let stride = 3 + sample;
mov r6, 3
add r8, r1, 14
load r7, [r8]
add r6, r6, r7
add r8, r1, 16
store [r8], r6
# PC 5545  L639  let left = node + stride;
add r8, r1, 3
load r6, [r8]
add r8, r1, 16
load r7, [r8]
add r6, r6, r7
add r8, r1, 17
store [r8], r6
# PC 5552  L640  let right = left + stride * quota(x);
sub r6, r2, r0
blt r6, 5, 1
store [r0], r1
add r8, r1, 9
load r6, [r8]
add r8, r0, 2
store [r8], r6
mov r1, r0
add r0, r0, 5
call r3, 5465  # PC 5561  call quota
add r8, r1, 20
store [r8], r4
add r8, r1, 16
load r6, [r8]
add r8, r1, 20
load r7, [r8]
mul r6, r6, r7
add r8, r1, 19
store [r8], r6
add r8, r1, 17
load r6, [r8]
add r8, r1, 19
load r7, [r8]
add r6, r6, r7
add r8, r1, 18
store [r8], r6
# PC 5578  L641  let child = cursor + load(ctx + 10) * (1 + sample);
add r8, r1, 2
load r6, [r8]
mov r7, 10
add r6, r6, r7
add r8, r1, 24
store [r8], r6
add r8, r1, 24
load r6, [r8]
load r6, [r6]
add r8, r1, 23
store [r8], r6
mov r6, 1
add r8, r1, 14
load r7, [r8]
add r6, r6, r7
add r8, r1, 25
store [r8], r6
add r8, r1, 23
load r6, [r8]
add r8, r1, 25
load r7, [r8]
mul r6, r6, r7
add r8, r1, 22
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r1, 22
load r7, [r8]
add r6, r6, r7
add r8, r1, 21
store [r8], r6
# PC 5609  L642  store(node, tag);
add r8, r1, 3
load r6, [r8]
add r8, r1, 8
load r7, [r8]
store [r6], r7
# PC 5614  L643  store(node + 1, anchor);
add r8, r1, 3
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 26
store [r8], r6
add r8, r1, 26
load r6, [r8]
add r8, r1, 12
load r7, [r8]
store [r6], r7
# PC 5625  L644  store(node + 2, right);
add r8, r1, 3
load r6, [r8]
mov r7, 2
add r6, r6, r7
add r8, r1, 27
store [r8], r6
add r8, r1, 27
load r6, [r8]
add r8, r1, 18
load r7, [r8]
store [r6], r7
# PC 5636  L645  enqueue(right, dst + x, src + x, y, child, next);
add r8, r1, 5
load r6, [r8]
add r8, r1, 9
load r7, [r8]
add r6, r6, r7
add r8, r1, 29
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r1, 9
load r7, [r8]
add r6, r6, r7
add r8, r1, 30
store [r8], r6
sub r6, r2, r0
blt r6, 12, 1
store [r0], r1
add r8, r1, 18
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 29
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 30
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 10
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 21
load r6, [r8]
add r8, r0, 6
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 7
store [r8], r6
mov r1, r0
add r0, r0, 12
call r3, 5406  # PC 5679  call enqueue
add r8, r1, 28
store [r8], r4
# PC 5682  L646  return enqueue(left, dst, src, x, child, right);
sub r6, r2, r0
blt r6, 12, 1
store [r0], r1
add r8, r1, 17
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 9
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 21
load r6, [r8]
add r8, r0, 6
store [r8], r6
add r8, r1, 18
load r6, [r8]
add r8, r0, 7
store [r8], r6
mov r1, r0
add r0, r0, 12
call r3, 5406  # PC 5711  call enqueue
add r8, r1, 31
store [r8], r4
add r8, r1, 31
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# process  |  BuildQuery.ramlang L651
add r8, r1, 1  # PC 5722  fn process(ctx, node)  frame 17
store [r8], r3
# PC 5724  L652  let src = load(node);
add r8, r1, 3
load r6, [r8]
load r6, [r6]
add r8, r1, 4
store [r8], r6
# PC 5729  L653  let dst = load(node + 1);
add r8, r1, 3
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 6
store [r8], r6
add r8, r1, 6
load r6, [r8]
load r6, [r6]
add r8, r1, 5
store [r8], r6
# PC 5740  L654  let len = load(node + 2);
add r8, r1, 3
load r6, [r8]
mov r7, 2
add r6, r6, r7
add r8, r1, 8
store [r8], r6
add r8, r1, 8
load r6, [r8]
load r6, [r6]
add r8, r1, 7
store [r8], r6
# PC 5751  L655  let cursor = load(node + 3);
add r8, r1, 3
load r6, [r8]
mov r7, 3
add r6, r6, r7
add r8, r1, 10
store [r8], r6
add r8, r1, 10
load r6, [r8]
load r6, [r6]
add r8, r1, 9
store [r8], r6
# PC 5762  L656  let next = load(node + 4);
add r8, r1, 3
load r6, [r8]
mov r7, 4
add r6, r6, r7
add r8, r1, 12
store [r8], r6
add r8, r1, 12
load r6, [r8]
load r6, [r6]
add r8, r1, 11
store [r8], r6
# PC 5773  L657  if (len == 1)
add r8, r1, 7
load r6, [r8]
mov r7, 1
beq r6, r7, 5778
jmp 5806
# PC 5778  L658  store(node, 1);
add r8, r1, 3
load r6, [r8]
mov r7, 1
store [r6], r7
# PC 5782  L659  store(node + 1, load(src));
add r8, r1, 3
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 13
store [r8], r6
add r8, r1, 4
load r6, [r8]
load r6, [r6]
add r8, r1, 14
store [r8], r6
add r8, r1, 13
load r6, [r8]
add r8, r1, 14
load r7, [r8]
store [r6], r7
# PC 5798  L660  return next;
add r8, r1, 11
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
# PC 5806  L662  if (1 < len)
mov r6, 1
add r8, r1, 7
load r7, [r8]
blt r6, r7, 5811
jmp 5892
# PC 5811  L663  let tag = sample_node(ctx, src, len, dst, node, cursor);
sub r6, r2, r0
blt r6, 19, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 6
store [r8], r6
add r8, r1, 9
load r6, [r8]
add r8, r0, 7
store [r8], r6
mov r1, r0
add r0, r0, 19
call r3, 5253  # PC 5840  call sample_node
add r8, r1, 15
store [r8], r4
# PC 5843  L664  if (tag != 0)
add r8, r1, 15
load r6, [r8]
mov r7, 0
bne r6, r7, 5848
jmp 5892
# PC 5848  L665  return fork(ctx, node, src, dst, cursor, next, tag);
sub r6, r2, r0
blt r6, 32, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 9
load r6, [r8]
add r8, r0, 6
store [r8], r6
add r8, r1, 11
load r6, [r8]
add r8, r0, 7
store [r8], r6
add r8, r1, 15
load r6, [r8]
add r8, r0, 8
store [r8], r6
mov r1, r0
add r0, r0, 32
call r3, 5499  # PC 5881  call fork
add r8, r1, 16
store [r8], r4
add r8, r1, 16
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
# PC 5892  L668  store(node, 0);
add r8, r1, 3
load r6, [r8]
mov r7, 0
store [r6], r7
# PC 5896  L669  return next;
add r8, r1, 11
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# grow  |  BuildQuery.ramlang L674
add r8, r1, 1  # PC 5904  fn grow(ctx, head)  frame 4
store [r8], r3
# PC 5906  L675  while (head != 0)
add r8, r1, 3
load r6, [r8]
mov r7, 0
bne r6, r7, 5911
jmp 5928
# PC 5911  L676  head = process(ctx, head);
sub r6, r2, r0
blt r6, 17, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 17
call r3, 5722  # PC 5924  call process
add r8, r1, 3
store [r8], r4
jmp 5906
# PC 5928  L678  return 0;
mov r4, 0
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# init_ids  |  BuildQuery.ramlang L682
add r8, r1, 1  # PC 5935  fn init_ids(dst, n)  frame 6
store [r8], r3
# PC 5937  L683  let i = 0;
mov r6, 0
add r8, r1, 4
store [r8], r6
# PC 5940  L684  while (i < n)
add r8, r1, 4
load r6, [r8]
add r8, r1, 3
load r7, [r8]
blt r6, r7, 5946
jmp 5965
# PC 5946  L685  store(dst + i, i);
add r8, r1, 2
load r6, [r8]
add r8, r1, 4
load r7, [r8]
add r6, r6, r7
add r8, r1, 5
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r1, 4
load r7, [r8]
store [r6], r7
# PC 5958  L686  i = i + 1;
add r8, r1, 4
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 4
store [r8], r6
jmp 5940
# PC 5965  L688  return 0;
mov r4, 0
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# build_tree  |  BuildQuery.ramlang L693
add r8, r1, 1  # PC 5972  fn build_tree(ctx, ids, i)  frame 28
store [r8], r3
# PC 5974  L694  let n = load(ctx);
add r8, r1, 2
load r6, [r8]
load r6, [r6]
add r8, r1, 5
store [r8], r6
# PC 5979  L695  let root = 4 * load(ctx + 1) * n + load(ctx + 12) * i;
add r8, r1, 2
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 10
store [r8], r6
add r8, r1, 10
load r6, [r8]
load r6, [r6]
add r8, r1, 9
store [r8], r6
mov r6, 4
add r8, r1, 9
load r7, [r8]
mul r6, r6, r7
add r8, r1, 8
store [r8], r6
add r8, r1, 8
load r6, [r8]
add r8, r1, 5
load r7, [r8]
mul r6, r6, r7
add r8, r1, 7
store [r8], r6
add r8, r1, 2
load r6, [r8]
mov r7, 12
add r6, r6, r7
add r8, r1, 13
store [r8], r6
add r8, r1, 13
load r6, [r8]
load r6, [r6]
add r8, r1, 12
store [r8], r6
add r8, r1, 12
load r6, [r8]
add r8, r1, 4
load r7, [r8]
mul r6, r6, r7
add r8, r1, 11
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r1, 11
load r7, [r8]
add r6, r6, r7
add r8, r1, 6
store [r8], r6
# PC 6028  L696  let block = load(ctx + 10) * (1 + load(ctx + 11));
add r8, r1, 2
load r6, [r8]
mov r7, 10
add r6, r6, r7
add r8, r1, 16
store [r8], r6
add r8, r1, 16
load r6, [r8]
load r6, [r6]
add r8, r1, 15
store [r8], r6
add r8, r1, 2
load r6, [r8]
mov r7, 11
add r6, r6, r7
add r8, r1, 19
store [r8], r6
add r8, r1, 19
load r6, [r8]
load r6, [r6]
add r8, r1, 18
store [r8], r6
mov r6, 1
add r8, r1, 18
load r7, [r8]
add r6, r6, r7
add r8, r1, 17
store [r8], r6
add r8, r1, 15
load r6, [r8]
add r8, r1, 17
load r7, [r8]
mul r6, r6, r7
add r8, r1, 14
store [r8], r6
# PC 6063  L697  let cursor = load(ctx + 8) * block * i;
add r8, r1, 2
load r6, [r8]
mov r7, 8
add r6, r6, r7
add r8, r1, 23
store [r8], r6
add r8, r1, 23
load r6, [r8]
load r6, [r6]
add r8, r1, 22
store [r8], r6
add r8, r1, 22
load r6, [r8]
add r8, r1, 14
load r7, [r8]
mul r6, r6, r7
add r8, r1, 21
store [r8], r6
add r8, r1, 21
load r6, [r8]
add r8, r1, 4
load r7, [r8]
mul r6, r6, r7
add r8, r1, 20
store [r8], r6
# PC 6088  L698  init_ids(ids, n);
sub r6, r2, r0
blt r6, 6, 1
store [r0], r1
add r8, r1, 3
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 6
call r3, 5935  # PC 6101  call init_ids
add r8, r1, 24
store [r8], r4
# PC 6104  L699  enqueue(root, ids, ids + n, n, cursor, 0);
add r8, r1, 3
load r6, [r8]
add r8, r1, 5
load r7, [r8]
add r6, r6, r7
add r8, r1, 26
store [r8], r6
sub r6, r2, r0
blt r6, 12, 1
store [r0], r1
add r8, r1, 6
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 26
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 20
load r6, [r8]
add r8, r0, 6
store [r8], r6
mov r6, 0
add r8, r0, 7
store [r8], r6
mov r1, r0
add r0, r0, 12
call r3, 5406  # PC 6139  call enqueue
add r8, r1, 25
store [r8], r4
# PC 6142  L700  return grow(ctx, root);
sub r6, r2, r0
blt r6, 4, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 4
call r3, 5904  # PC 6155  call grow
add r8, r1, 27
store [r8], r4
add r8, r1, 27
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# build  |  BuildQuery.ramlang L705
add r8, r1, 1  # PC 6166  fn build(ctx)  frame 9
store [r8], r3
# PC 6168  L706  let ids = load(ctx + 5);
add r8, r1, 2
load r6, [r8]
mov r7, 5
add r6, r6, r7
add r8, r1, 4
store [r8], r6
add r8, r1, 4
load r6, [r8]
load r6, [r6]
add r8, r1, 3
store [r8], r6
# PC 6179  L707  let copies = load(ctx + 9);
add r8, r1, 2
load r6, [r8]
mov r7, 9
add r6, r6, r7
add r8, r1, 6
store [r8], r6
add r8, r1, 6
load r6, [r8]
load r6, [r6]
add r8, r1, 5
store [r8], r6
# PC 6190  L708  let i = 0;
mov r6, 0
add r8, r1, 7
store [r8], r6
# PC 6193  L709  while (i < copies)
add r8, r1, 7
load r6, [r8]
add r8, r1, 5
load r7, [r8]
blt r6, r7, 6199
jmp 6226
# PC 6199  L710  build_tree(ctx, ids, i);
sub r6, r2, r0
blt r6, 28, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 4
store [r8], r6
mov r1, r0
add r0, r0, 28
call r3, 5972  # PC 6216  call build_tree
add r8, r1, 8
store [r8], r4
# PC 6219  L711  i = i + 1;
add r8, r1, 7
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 7
store [r8], r6
jmp 6193
# PC 6226  L713  return ids;
add r8, r1, 3
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# Build entry adapter
# -------------------

# Place the temporary context at 4*d*n, immediately after the data.
mul r11, 4, r1  # PC 6234  Prepare context
mul r11, r11, r0
add r8, r11, 5
store [r8], r5
add r8, r11, 4
store [r8], r4
add r8, r11, 3
store [r8], r3
add r8, r11, 2
store [r8], r2
add r8, r11, 1
store [r8], r1
add r8, r11, 0
store [r8], r0
# PC 6248  Use a 65-word stack above the first 14 context slots for retained_size.
mov r12, r11
add r0, r11, 14
add r2, r0, 65
mov r5, 0
mov r1, 0
sub r6, r2, r0
blt r6, 57, 1
store [r0], r1
add r8, r0, 2
store [r8], r12
mov r1, r0
add r0, r0, 57
call r3, 185  # PC 6260  call retained_size
# PC 6261  Compute the permanent context address K + 18*n + 4*d.
sub r10, r0, 14
load r11, [r10]
mul r11, 18, r11
add r11, r4, r11
add r8, r10, 1
load r8, [r8]
mul r8, 4, r8
add r11, r11, r8
# PC 6269  Copy slots 13 through 0 to the permanent context.
add r8, r11, 13
add r9, r10, 13
load r9, [r9]
store [r8], r9
add r8, r11, 12
add r9, r10, 12
load r9, [r9]
store [r8], r9
add r8, r11, 11
add r9, r10, 11
load r9, [r9]
store [r8], r9
add r8, r11, 10
add r9, r10, 10
load r9, [r9]
store [r8], r9
add r8, r11, 9
add r9, r10, 9
load r9, [r9]
store [r8], r9
add r8, r11, 8
add r9, r10, 8
load r9, [r9]
store [r8], r9
add r8, r11, 7
add r9, r10, 7
load r9, [r9]
store [r8], r9
add r8, r11, 6
add r9, r10, 6
load r9, [r9]
store [r8], r9
add r8, r11, 5
add r9, r10, 5
load r9, [r9]
store [r8], r9
add r8, r11, 4
add r9, r10, 4
load r9, [r9]
store [r8], r9
add r8, r11, 3
add r9, r10, 3
load r9, [r9]
store [r8], r9
add r8, r11, 2
add r9, r10, 2
load r9, [r9]
store [r8], r9
add r8, r11, 1
add r9, r10, 1
load r9, [r9]
store [r8], r9
add r8, r11, 0
add r9, r10, 0
load r9, [r9]
store [r8], r9
# Set up the permanent stack at ctx + 256 and pass ctx to build.
mov r12, r11  # PC 6325  Reserve 345 stack words
add r0, r11, 256
add r2, r0, 345
mov r5, 0
mov r1, 0
sub r6, r2, r0
blt r6, 9, 1
store [r0], r1
add r8, r0, 2
store [r8], r12
mov r1, r0
add r0, r0, 9
call r3, 6166  # PC 6337  call build
# PC 6338  Return K, the length of the data and forest in words.
mov r0, r4
halt  # PC 6339  Success. Result in r0

# QUERY  |  5,015 instructions  |  PCs 0 through 5014
# ===================================================
# Restart at PC 0 with r5 = K and the query at address K, just after the
# retained prefix. The adapter at PC 4985 calls query at PC 4914. The result
# in r0 is a one-based data ID, or zero if every tree failed.

jmp 4985  # PC 0  Query entry. r0..r5 = n, d, k, B, w, kept
mov r5, 2  # PC 1  Stack exhaustion
halt

# Shared routines
# ---------------

# carry  |  BuildQuery.ramlang L38
add r8, r1, 1  # PC 3  fn carry(x, y, width)  frame 14
store [r8], r3
# PC 5  L39   let k = width >> 1;
add r8, r1, 4
load r6, [r8]
mov r7, 1
shr r6, r6, r7
add r8, r1, 5
store [r8], r6
# PC 11  L40   let bias = ((0 - 1) >> 1) + 1;
mov r6, 0
mov r7, 1
sub r6, r6, r7
add r8, r1, 8
store [r8], r6
add r8, r1, 8
load r6, [r8]
mov r7, 1
shr r6, r6, r7
add r8, r1, 7
store [r8], r6
add r8, r1, 7
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 6
store [r8], r6
# PC 28  L41   return ((x + bias) >> k) - (bias >> k) + y;
add r8, r1, 2
load r6, [r8]
add r8, r1, 6
load r7, [r8]
add r6, r6, r7
add r8, r1, 12
store [r8], r6
add r8, r1, 12
load r6, [r8]
add r8, r1, 5
load r7, [r8]
shr r6, r6, r7
add r8, r1, 11
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r1, 5
load r7, [r8]
shr r6, r6, r7
add r8, r1, 13
store [r8], r6
add r8, r1, 11
load r6, [r8]
add r8, r1, 13
load r7, [r8]
sub r6, r6, r7
add r8, r1, 10
store [r8], r6
add r8, r1, 10
load r6, [r8]
add r8, r1, 3
load r7, [r8]
add r6, r6, r7
add r8, r1, 9
store [r8], r6
add r8, r1, 9
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# norm  |  BuildQuery.ramlang L47
add r8, r1, 1  # PC 71  fn norm(buffer)  frame 3
store [r8], r3
# PC 73  Save the stack pointer before using r0 for the buffer address.
mov r10, r0
add r8, r1, 2
load r0, [r8]
norm  # PC 76  Signed norm port. r0 = vector address on entry, signed reply on return
# PC 77  Move the reply to the result register and restore the stack pointer.
mov r4, r0
mov r0, r10
# PC 79  Restore the link and release the three-word frame.
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# count_digits  |  BuildQuery.ramlang L51
add r8, r1, 1  # PC 85  fn count_digits(x, shift)  frame 5
store [r8], r3
# PC 87  L52   let count = 0;
mov r6, 0
add r8, r1, 4
store [r8], r6
# PC 90  L53   while (x != 0)
add r8, r1, 2
load r6, [r8]
mov r7, 0
bne r6, r7, 95
jmp 109
# PC 95  L54   x = x >> shift;
add r8, r1, 2
load r6, [r8]
add r8, r1, 3
load r7, [r8]
shr r6, r6, r7
add r8, r1, 2
store [r8], r6
# PC 102  L55   count = count + 1;
add r8, r1, 4
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 4
store [r8], r6
jmp 90
# PC 109  L57   return count;
add r8, r1, 4
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# quotient  |  BuildQuery.ramlang L61
add r8, r1, 1  # PC 117  fn quotient(x, k)  frame 5
store [r8], r3
# PC 119  L62   let q = 0;
mov r6, 0
add r8, r1, 4
store [r8], r6
# PC 122  L63   while (k <= x)
add r8, r1, 3
load r6, [r8]
add r8, r1, 2
load r7, [r8]
ble r6, r7, 128
jmp 142
# PC 128  L64   x = x - k;
add r8, r1, 2
load r6, [r8]
add r8, r1, 3
load r7, [r8]
sub r6, r6, r7
add r8, r1, 2
store [r8], r6
# PC 135  L65   q = q + 1;
add r8, r1, 4
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 4
store [r8], r6
jmp 122
# PC 142  L67   return q;
add r8, r1, 4
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# power  |  BuildQuery.ramlang L71
add r8, r1, 1  # PC 150  fn power(width, exponent)  frame 8
store [r8], r3
# PC 152  L72   return ((0 - 1) >> (width - exponent)) + 1;
mov r6, 0
mov r7, 1
sub r6, r6, r7
add r8, r1, 6
store [r8], r6
add r8, r1, 2
load r6, [r8]
add r8, r1, 3
load r7, [r8]
sub r6, r6, r7
add r8, r1, 7
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r1, 7
load r7, [r8]
shr r6, r6, r7
add r8, r1, 5
store [r8], r6
add r8, r1, 5
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 4
store [r8], r6
add r8, r1, 4
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# retained_size  |  BuildQuery.ramlang L78
add r8, r1, 1  # PC 185  fn retained_size(ctx)  frame 57
store [r8], r3
# PC 187  L79   let n = load(ctx);
add r8, r1, 2
load r6, [r8]
load r6, [r6]
add r8, r1, 3
store [r8], r6
# PC 192  L80   let d = load(ctx + 1);
add r8, r1, 2
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 5
store [r8], r6
add r8, r1, 5
load r6, [r8]
load r6, [r6]
add r8, r1, 4
store [r8], r6
# PC 203  L81   let k = load(ctx + 2);
add r8, r1, 2
load r6, [r8]
mov r7, 2
add r6, r6, r7
add r8, r1, 7
store [r8], r6
add r8, r1, 7
load r6, [r8]
load r6, [r6]
add r8, r1, 6
store [r8], r6
# PC 214  L82   let width = load(ctx + 4);
add r8, r1, 2
load r6, [r8]
mov r7, 4
add r6, r6, r7
add r8, r1, 9
store [r8], r6
add r8, r1, 9
load r6, [r8]
load r6, [r6]
add r8, r1, 8
store [r8], r6
# PC 225  L84   let levels = count_digits(4 * d - 1, 2) + 1;
mov r6, 4
add r8, r1, 4
load r7, [r8]
mul r6, r6, r7
add r8, r1, 13
store [r8], r6
add r8, r1, 13
load r6, [r8]
mov r7, 1
sub r6, r6, r7
add r8, r1, 12
store [r8], r6
sub r6, r2, r0
blt r6, 5, 1
store [r0], r1
add r8, r1, 12
load r6, [r8]
add r8, r0, 2
store [r8], r6
mov r6, 2
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 5
call r3, 85  # PC 249  call count_digits
add r8, r1, 11
store [r8], r4
add r8, r1, 11
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 10
store [r8], r6
# PC 258  L85   let digits = 30 + count_digits(d * k - 1, 1);
add r8, r1, 4
load r6, [r8]
add r8, r1, 6
load r7, [r8]
mul r6, r6, r7
add r8, r1, 17
store [r8], r6
add r8, r1, 17
load r6, [r8]
mov r7, 1
sub r6, r6, r7
add r8, r1, 16
store [r8], r6
sub r6, r2, r0
blt r6, 5, 1
store [r0], r1
add r8, r1, 16
load r6, [r8]
add r8, r0, 2
store [r8], r6
mov r6, 1
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 5
call r3, 85  # PC 283  call count_digits
add r8, r1, 15
store [r8], r4
mov r6, 30
add r8, r1, 15
load r7, [r8]
add r6, r6, r7
add r8, r1, 14
store [r8], r6
# PC 292  L86   let depth = count_digits(n - 1, 1);
add r8, r1, 3
load r6, [r8]
mov r7, 1
sub r6, r6, r7
add r8, r1, 19
store [r8], r6
sub r6, r2, r0
blt r6, 5, 1
store [r0], r1
add r8, r1, 19
load r6, [r8]
add r8, r0, 2
store [r8], r6
mov r6, 1
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 5
call r3, 85  # PC 310  call count_digits
add r8, r1, 18
store [r8], r4
# PC 313  L87   let height = 4096 * depth + 1;
mov r6, 4096
add r8, r1, 18
load r7, [r8]
mul r6, r6, r7
add r8, r1, 21
store [r8], r6
add r8, r1, 21
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 20
store [r8], r6
# PC 325  L88   let copies = power(width, quotient(depth + k - 1, k)) * 7;
add r8, r1, 18
load r6, [r8]
add r8, r1, 6
load r7, [r8]
add r6, r6, r7
add r8, r1, 26
store [r8], r6
add r8, r1, 26
load r6, [r8]
mov r7, 1
sub r6, r6, r7
add r8, r1, 25
store [r8], r6
sub r6, r2, r0
blt r6, 5, 1
store [r0], r1
add r8, r1, 25
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 5
call r3, 117  # PC 351  call quotient
add r8, r1, 24
store [r8], r4
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 8
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 24
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 367  call power
add r8, r1, 23
store [r8], r4
add r8, r1, 23
load r6, [r8]
mov r7, 7
mul r6, r6, r7
add r8, r1, 22
store [r8], r6
# PC 376  L89   let cap = 4096 * (14 + count_digits(k, 1));
sub r6, r2, r0
blt r6, 5, 1
store [r0], r1
add r8, r1, 6
load r6, [r8]
add r8, r0, 2
store [r8], r6
mov r6, 1
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 5
call r3, 85  # PC 388  call count_digits
add r8, r1, 29
store [r8], r4
mov r6, 14
add r8, r1, 29
load r7, [r8]
add r6, r6, r7
add r8, r1, 28
store [r8], r6
mov r6, 4096
add r8, r1, 28
load r7, [r8]
mul r6, r6, r7
add r8, r1, 27
store [r8], r6
# PC 403  L91   let iterations = power(width, 14 * digits);
mov r6, 14
add r8, r1, 14
load r7, [r8]
mul r6, r6, r7
add r8, r1, 31
store [r8], r6
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 8
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 31
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 422  call power
add r8, r1, 30
store [r8], r4
# PC 425  L92   let sample = levels * (iterations * (20 * digits * d)) + levels * d;
mov r6, 20
add r8, r1, 14
load r7, [r8]
mul r6, r6, r7
add r8, r1, 36
store [r8], r6
add r8, r1, 36
load r6, [r8]
add r8, r1, 4
load r7, [r8]
mul r6, r6, r7
add r8, r1, 35
store [r8], r6
add r8, r1, 30
load r6, [r8]
add r8, r1, 35
load r7, [r8]
mul r6, r6, r7
add r8, r1, 34
store [r8], r6
add r8, r1, 10
load r6, [r8]
add r8, r1, 34
load r7, [r8]
mul r6, r6, r7
add r8, r1, 33
store [r8], r6
add r8, r1, 10
load r6, [r8]
add r8, r1, 4
load r7, [r8]
mul r6, r6, r7
add r8, r1, 37
store [r8], r6
add r8, r1, 33
load r6, [r8]
add r8, r1, 37
load r7, [r8]
add r6, r6, r7
add r8, r1, 32
store [r8], r6
# PC 466  L93   let tree = (3 + sample) * (4 * n);
mov r6, 3
add r8, r1, 32
load r7, [r8]
add r6, r6, r7
add r8, r1, 39
store [r8], r6
mov r6, 4
add r8, r1, 3
load r7, [r8]
mul r6, r6, r7
add r8, r1, 40
store [r8], r6
add r8, r1, 39
load r6, [r8]
add r8, r1, 40
load r7, [r8]
mul r6, r6, r7
add r8, r1, 38
store [r8], r6
# PC 485  L94   let kept = 4 * d * n + tree * copies;
mov r6, 4
add r8, r1, 4
load r7, [r8]
mul r6, r6, r7
add r8, r1, 43
store [r8], r6
add r8, r1, 43
load r6, [r8]
add r8, r1, 3
load r7, [r8]
mul r6, r6, r7
add r8, r1, 42
store [r8], r6
add r8, r1, 38
load r6, [r8]
add r8, r1, 22
load r7, [r8]
mul r6, r6, r7
add r8, r1, 44
store [r8], r6
add r8, r1, 42
load r6, [r8]
add r8, r1, 44
load r7, [r8]
add r6, r6, r7
add r8, r1, 41
store [r8], r6
# PC 512  L95   let radius = 70368744177664 * levels * (k * k);
mov r6, 70368744177664
add r8, r1, 10
load r7, [r8]
mul r6, r6, r7
add r8, r1, 46
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r1, 6
load r7, [r8]
mul r6, r6, r7
add r8, r1, 47
store [r8], r6
add r8, r1, 46
load r6, [r8]
add r8, r1, 47
load r7, [r8]
mul r6, r6, r7
add r8, r1, 45
store [r8], r6
# PC 532  L97   store(ctx + 5, kept);
add r8, r1, 2
load r6, [r8]
mov r7, 5
add r6, r6, r7
add r8, r1, 48
store [r8], r6
add r8, r1, 48
load r6, [r8]
add r8, r1, 41
load r7, [r8]
store [r6], r7
# PC 543  L98   store(ctx + 6, levels);
add r8, r1, 2
load r6, [r8]
mov r7, 6
add r6, r6, r7
add r8, r1, 49
store [r8], r6
add r8, r1, 49
load r6, [r8]
add r8, r1, 10
load r7, [r8]
store [r6], r7
# PC 554  L99   store(ctx + 7, digits);
add r8, r1, 2
load r6, [r8]
mov r7, 7
add r6, r6, r7
add r8, r1, 50
store [r8], r6
add r8, r1, 50
load r6, [r8]
add r8, r1, 14
load r7, [r8]
store [r6], r7
# PC 565  L100  store(ctx + 8, height);
add r8, r1, 2
load r6, [r8]
mov r7, 8
add r6, r6, r7
add r8, r1, 51
store [r8], r6
add r8, r1, 51
load r6, [r8]
add r8, r1, 20
load r7, [r8]
store [r6], r7
# PC 576  L101  store(ctx + 9, copies);
add r8, r1, 2
load r6, [r8]
mov r7, 9
add r6, r6, r7
add r8, r1, 52
store [r8], r6
add r8, r1, 52
load r6, [r8]
add r8, r1, 22
load r7, [r8]
store [r6], r7
# PC 587  L102  store(ctx + 10, cap);
add r8, r1, 2
load r6, [r8]
mov r7, 10
add r6, r6, r7
add r8, r1, 53
store [r8], r6
add r8, r1, 53
load r6, [r8]
add r8, r1, 27
load r7, [r8]
store [r6], r7
# PC 598  L103  store(ctx + 11, sample);
add r8, r1, 2
load r6, [r8]
mov r7, 11
add r6, r6, r7
add r8, r1, 54
store [r8], r6
add r8, r1, 54
load r6, [r8]
add r8, r1, 32
load r7, [r8]
store [r6], r7
# PC 609  L104  store(ctx + 12, tree);
add r8, r1, 2
load r6, [r8]
mov r7, 12
add r6, r6, r7
add r8, r1, 55
store [r8], r6
add r8, r1, 55
load r6, [r8]
add r8, r1, 38
load r7, [r8]
store [r6], r7
# PC 620  L105  store(ctx + 13, radius);
add r8, r1, 2
load r6, [r8]
mov r7, 13
add r6, r6, r7
add r8, r1, 56
store [r8], r6
add r8, r1, 56
load r6, [r8]
add r8, r1, 45
load r7, [r8]
store [r6], r7
# PC 631  L106  return kept;
add r8, r1, 41
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# wide_linear  |  BuildQuery.ramlang L115
add r8, r1, 1  # PC 639  fn wide_linear(out, x, a, y, b)  frame 16
store [r8], r3
# PC 641  L116  let i = 0;
mov r6, 0
add r8, r1, 7
store [r8], r6
# PC 644  L117  while (i < 5)
add r8, r1, 7
load r6, [r8]
mov r7, 5
blt r6, r7, 649
jmp 713
# PC 649  L118  store(out + i, a * load(x + i) + b * load(y + i));
add r8, r1, 2
load r6, [r8]
add r8, r1, 7
load r7, [r8]
add r6, r6, r7
add r8, r1, 8
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r1, 7
load r7, [r8]
add r6, r6, r7
add r8, r1, 12
store [r8], r6
add r8, r1, 12
load r6, [r8]
load r6, [r6]
add r8, r1, 11
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r1, 11
load r7, [r8]
mul r6, r6, r7
add r8, r1, 10
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r1, 7
load r7, [r8]
add r6, r6, r7
add r8, r1, 15
store [r8], r6
add r8, r1, 15
load r6, [r8]
load r6, [r6]
add r8, r1, 14
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r1, 14
load r7, [r8]
mul r6, r6, r7
add r8, r1, 13
store [r8], r6
add r8, r1, 10
load r6, [r8]
add r8, r1, 13
load r7, [r8]
add r6, r6, r7
add r8, r1, 9
store [r8], r6
add r8, r1, 8
load r6, [r8]
add r8, r1, 9
load r7, [r8]
store [r6], r7
# PC 706  L119  i = i + 1;
add r8, r1, 7
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 7
store [r8], r6
jmp 644
# PC 713  L121  return out;
add r8, r1, 2
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# wide_split  |  BuildQuery.ramlang L126
add r8, r1, 1  # PC 721  fn wide_split(out, a, b, c, width)  frame 23
store [r8], r3
# PC 723  L127  let half = width >> 1;
add r8, r1, 6
load r6, [r8]
mov r7, 1
shr r6, r6, r7
add r8, r1, 7
store [r8], r6
# PC 729  L128  let radix = power(width, half);
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 6
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 742  call power
add r8, r1, 8
store [r8], r4
# PC 745  L129  let extra = power(width, width % 2);
add r8, r1, 6
load r6, [r8]
mov r7, 2
mod r6, r6, r7
add r8, r1, 10
store [r8], r6
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 6
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 10
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 764  call power
add r8, r1, 9
store [r8], r4
# PC 767  L130  store(out, a % radix);
add r8, r1, 3
load r6, [r8]
add r8, r1, 8
load r7, [r8]
mod r6, r6, r7
add r8, r1, 11
store [r8], r6
add r8, r1, 2
load r6, [r8]
add r8, r1, 11
load r7, [r8]
store [r6], r7
# PC 779  L131  store(out + 1, a >> half);
add r8, r1, 2
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 12
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r1, 7
load r7, [r8]
shr r6, r6, r7
add r8, r1, 13
store [r8], r6
add r8, r1, 12
load r6, [r8]
add r8, r1, 13
load r7, [r8]
store [r6], r7
# PC 797  L132  store(out + 2, extra * (b % radix));
add r8, r1, 2
load r6, [r8]
mov r7, 2
add r6, r6, r7
add r8, r1, 14
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r1, 8
load r7, [r8]
mod r6, r6, r7
add r8, r1, 16
store [r8], r6
add r8, r1, 9
load r6, [r8]
add r8, r1, 16
load r7, [r8]
mul r6, r6, r7
add r8, r1, 15
store [r8], r6
add r8, r1, 14
load r6, [r8]
add r8, r1, 15
load r7, [r8]
store [r6], r7
# PC 822  L133  store(out + 3, extra * (b >> half));
add r8, r1, 2
load r6, [r8]
mov r7, 3
add r6, r6, r7
add r8, r1, 17
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r1, 7
load r7, [r8]
shr r6, r6, r7
add r8, r1, 19
store [r8], r6
add r8, r1, 9
load r6, [r8]
add r8, r1, 19
load r7, [r8]
mul r6, r6, r7
add r8, r1, 18
store [r8], r6
add r8, r1, 17
load r6, [r8]
add r8, r1, 18
load r7, [r8]
store [r6], r7
# PC 847  L134  store(out + 4, extra * extra * c);
add r8, r1, 2
load r6, [r8]
mov r7, 4
add r6, r6, r7
add r8, r1, 20
store [r8], r6
add r8, r1, 9
load r6, [r8]
add r8, r1, 9
load r7, [r8]
mul r6, r6, r7
add r8, r1, 22
store [r8], r6
add r8, r1, 22
load r6, [r8]
add r8, r1, 5
load r7, [r8]
mul r6, r6, r7
add r8, r1, 21
store [r8], r6
add r8, r1, 20
load r6, [r8]
add r8, r1, 21
load r7, [r8]
store [r6], r7
# PC 872  L135  return out;
add r8, r1, 2
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# wide_input  |  BuildQuery.ramlang L139
add r8, r1, 1  # PC 880  fn wide_input(out, ptr, width)  frame 15
store [r8], r3
# PC 882  L140  let sign = load(ptr);
add r8, r1, 3
load r6, [r8]
load r6, [r6]
add r8, r1, 5
store [r8], r6
# PC 887  L141  wide_split(out, load(ptr + 1), load(ptr + 2), load(ptr + 3), width);
add r8, r1, 3
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 8
store [r8], r6
add r8, r1, 8
load r6, [r8]
load r6, [r6]
add r8, r1, 7
store [r8], r6
add r8, r1, 3
load r6, [r8]
mov r7, 2
add r6, r6, r7
add r8, r1, 10
store [r8], r6
add r8, r1, 10
load r6, [r8]
load r6, [r6]
add r8, r1, 9
store [r8], r6
add r8, r1, 3
load r6, [r8]
mov r7, 3
add r6, r6, r7
add r8, r1, 12
store [r8], r6
add r8, r1, 12
load r6, [r8]
load r6, [r6]
add r8, r1, 11
store [r8], r6
sub r6, r2, r0
blt r6, 23, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 9
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 11
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 23
call r3, 721  # PC 945  call wide_split
add r8, r1, 6
store [r8], r4
# PC 948  L142  if (sign != 0)
add r8, r1, 5
load r6, [r8]
mov r7, 0
bne r6, r7, 953
jmp 985
# PC 953  L143  wide_linear(out, out, 0 - 1, out, 0);
mov r6, 0
mov r7, 1
sub r6, r6, r7
add r8, r1, 14
store [r8], r6
sub r6, r2, r0
blt r6, 16, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 2
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 14
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 2
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r6, 0
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 16
call r3, 639  # PC 982  call wide_linear
add r8, r1, 13
store [r8], r4
# PC 985  L145  return out;
add r8, r1, 2
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# wide_unit  |  BuildQuery.ramlang L149
add r8, r1, 1  # PC 993  fn wide_unit(out, precision, width)  frame 8
store [r8], r3
# PC 995  L150  let high = 0;
mov r6, 0
add r8, r1, 5
store [r8], r6
# PC 998  L151  if (precision == width)
add r8, r1, 3
load r6, [r8]
add r8, r1, 4
load r7, [r8]
beq r6, r7, 1004
jmp 1007
# PC 1004  L152  high = 1;
mov r6, 1
add r8, r1, 5
store [r8], r6
# PC 1007  L154  return wide_split(out, power(width, precision), high, 0, width);
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 4
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 1020  call power
add r8, r1, 7
store [r8], r4
sub r6, r2, r0
blt r6, 23, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 4
store [r8], r6
mov r6, 0
add r8, r0, 5
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 23
call r3, 721  # PC 1047  call wide_split
add r8, r1, 6
store [r8], r4
add r8, r1, 6
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# wide_ge  |  BuildQuery.ramlang L158
add r8, r1, 1  # PC 1058  fn wide_ge(x, y, factor, width)  frame 19
store [r8], r3
# PC 1060  L159  let t = load(x) - factor * load(y);
add r8, r1, 2
load r6, [r8]
load r6, [r6]
add r8, r1, 7
store [r8], r6
add r8, r1, 3
load r6, [r8]
load r6, [r6]
add r8, r1, 9
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r1, 9
load r7, [r8]
mul r6, r6, r7
add r8, r1, 8
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r1, 8
load r7, [r8]
sub r6, r6, r7
add r8, r1, 6
store [r8], r6
# PC 1084  L160  let i = 1;
mov r6, 1
add r8, r1, 10
store [r8], r6
# PC 1087  L161  while (i < 5)
add r8, r1, 10
load r6, [r8]
mov r7, 5
blt r6, r7, 1092
jmp 1157
# PC 1092  L162  t = carry(t, load(x + i) - factor * load(y + i), width);
add r8, r1, 2
load r6, [r8]
add r8, r1, 10
load r7, [r8]
add r6, r6, r7
add r8, r1, 13
store [r8], r6
add r8, r1, 13
load r6, [r8]
load r6, [r6]
add r8, r1, 12
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r1, 10
load r7, [r8]
add r6, r6, r7
add r8, r1, 16
store [r8], r6
add r8, r1, 16
load r6, [r8]
load r6, [r6]
add r8, r1, 15
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r1, 15
load r7, [r8]
mul r6, r6, r7
add r8, r1, 14
store [r8], r6
add r8, r1, 12
load r6, [r8]
add r8, r1, 14
load r7, [r8]
sub r6, r6, r7
add r8, r1, 11
store [r8], r6
sub r6, r2, r0
blt r6, 14, 1
store [r0], r1
add r8, r1, 6
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 11
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 4
store [r8], r6
mov r1, r0
add r0, r0, 14
call r3, 3  # PC 1147  call carry
add r8, r1, 6
store [r8], r4
# PC 1150  L163  i = i + 1;
add r8, r1, 10
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 10
store [r8], r6
jmp 1087
# PC 1157  L165  if (t < power(width, width - 1))
add r8, r1, 5
load r6, [r8]
mov r7, 1
sub r6, r6, r7
add r8, r1, 18
store [r8], r6
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 5
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 18
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 1176  call power
add r8, r1, 17
store [r8], r4
add r8, r1, 6
load r6, [r8]
add r8, r1, 17
load r7, [r8]
blt r6, r7, 1185
jmp 1192
# PC 1185  L166  return 1;
mov r4, 1
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
# PC 1192  L168  return 0;
mov r4, 0
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# wide_abs  |  BuildQuery.ramlang L172
add r8, r1, 1  # PC 1199  fn wide_abs(out, x, width)  frame 8
store [r8], r3
# PC 1201  L173  let a = 1;
mov r6, 1
add r8, r1, 5
store [r8], r6
# PC 1204  L174  if (wide_ge(x, x, 0, width) == 0)
sub r6, r2, r0
blt r6, 19, 1
store [r0], r1
add r8, r1, 3
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r6, 0
add r8, r0, 4
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r1, r0
add r0, r0, 19
call r3, 1058  # PC 1224  call wide_ge
add r8, r1, 6
store [r8], r4
add r8, r1, 6
load r6, [r8]
mov r7, 0
beq r6, r7, 1232
jmp 1237
# PC 1232  L175  a = 0 - 1;
mov r6, 0
mov r7, 1
sub r6, r6, r7
add r8, r1, 5
store [r8], r6
# PC 1237  L177  return wide_linear(out, x, a, x, 0);
sub r6, r2, r0
blt r6, 16, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r6, 0
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 16
call r3, 639  # PC 1261  call wide_linear
add r8, r1, 7
store [r8], r4
add r8, r1, 7
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# wide_max  |  BuildQuery.ramlang L181
add r8, r1, 1  # PC 1272  fn wide_max(out, x, y, width)  frame 9
store [r8], r3
# PC 1274  L182  if (wide_ge(x, y, 1, width) == 1)
sub r6, r2, r0
blt r6, 19, 1
store [r0], r1
add r8, r1, 3
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r6, 1
add r8, r0, 4
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r1, r0
add r0, r0, 19
call r3, 1058  # PC 1294  call wide_ge
add r8, r1, 6
store [r8], r4
add r8, r1, 6
load r6, [r8]
mov r7, 1
beq r6, r7, 1302
jmp 1336
# PC 1302  L183  return wide_linear(out, x, 1, x, 0);
sub r6, r2, r0
blt r6, 16, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r6, 1
add r8, r0, 4
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r6, 0
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 16
call r3, 639  # PC 1325  call wide_linear
add r8, r1, 7
store [r8], r4
add r8, r1, 7
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
# PC 1336  L185  return wide_linear(out, y, 1, y, 0);
sub r6, r2, r0
blt r6, 16, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r6, 1
add r8, r0, 4
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r6, 0
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 16
call r3, 639  # PC 1359  call wide_linear
add r8, r1, 8
store [r8], r4
add r8, r1, 8
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# wide_div  |  BuildQuery.ramlang L190
add r8, r1, 1  # PC 1370  fn wide_div(x, den, bits, width)  frame 12
store [r8], r3
# PC 1372  L191  let z = power(width, bits);
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 5
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 1385  call power
add r8, r1, 6
store [r8], r4
# PC 1388  L192  let lo = 0 - z;
mov r6, 0
add r8, r1, 6
load r7, [r8]
sub r6, r6, r7
add r8, r1, 7
store [r8], r6
# PC 1394  L193  let step = z + z;
add r8, r1, 6
load r6, [r8]
add r8, r1, 6
load r7, [r8]
add r6, r6, r7
add r8, r1, 8
store [r8], r6
# PC 1401  L194  let rounds = bits + 2;
add r8, r1, 4
load r6, [r8]
mov r7, 2
add r6, r6, r7
add r8, r1, 9
store [r8], r6
# PC 1407  L195  while (rounds != 0)
add r8, r1, 9
load r6, [r8]
mov r7, 0
bne r6, r7, 1412
jmp 1465
# PC 1412  L196  let mid = lo + step;
add r8, r1, 7
load r6, [r8]
add r8, r1, 8
load r7, [r8]
add r6, r6, r7
add r8, r1, 10
store [r8], r6
# PC 1419  L197  if (wide_ge(x, den, mid, width) == 1)
sub r6, r2, r0
blt r6, 19, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 10
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r1, r0
add r0, r0, 19
call r3, 1058  # PC 1440  call wide_ge
add r8, r1, 11
store [r8], r4
add r8, r1, 11
load r6, [r8]
mov r7, 1
beq r6, r7, 1448
jmp 1452
# PC 1448  L198  lo = mid;
add r8, r1, 10
load r6, [r8]
add r8, r1, 7
store [r8], r6
# PC 1452  L200  step = step >> 1;
add r8, r1, 8
load r6, [r8]
mov r7, 1
shr r6, r6, r7
add r8, r1, 8
store [r8], r6
# PC 1458  L201  rounds = rounds - 1;
add r8, r1, 9
load r6, [r8]
mov r7, 1
sub r6, r6, r7
add r8, r1, 9
store [r8], r6
jmp 1407
# PC 1465  L203  return lo;
add r8, r1, 7
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# difference  |  BuildQuery.ramlang L210
add r8, r1, 1  # PC 1473  fn difference(tmp, x, y, i, width)  frame 15
store [r8], r3
# PC 1475  L211  let offset = 4 * i;
mov r6, 4
add r8, r1, 5
load r7, [r8]
mul r6, r6, r7
add r8, r1, 7
store [r8], r6
# PC 1481  L212  let other = tmp + 5;
add r8, r1, 2
load r6, [r8]
mov r7, 5
add r6, r6, r7
add r8, r1, 8
store [r8], r6
# PC 1487  L213  wide_input(tmp, x + offset, width);
add r8, r1, 3
load r6, [r8]
add r8, r1, 7
load r7, [r8]
add r6, r6, r7
add r8, r1, 10
store [r8], r6
sub r6, r2, r0
blt r6, 15, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 10
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r0, 4
store [r8], r6
mov r1, r0
add r0, r0, 15
call r3, 880  # PC 1511  call wide_input
add r8, r1, 9
store [r8], r4
# PC 1514  L214  wide_input(other, y + offset, width);
add r8, r1, 4
load r6, [r8]
add r8, r1, 7
load r7, [r8]
add r6, r6, r7
add r8, r1, 12
store [r8], r6
sub r6, r2, r0
blt r6, 15, 1
store [r0], r1
add r8, r1, 8
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 12
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r0, 4
store [r8], r6
mov r1, r0
add r0, r0, 15
call r3, 880  # PC 1538  call wide_input
add r8, r1, 11
store [r8], r4
# PC 1541  L215  return wide_linear(tmp, tmp, 1, other, 0 - 1);
mov r6, 0
mov r7, 1
sub r6, r6, r7
add r8, r1, 14
store [r8], r6
sub r6, r2, r0
blt r6, 16, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 2
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r6, 1
add r8, r0, 4
store [r8], r6
add r8, r1, 8
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 14
load r6, [r8]
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 16
call r3, 639  # PC 1570  call wide_linear
add r8, r1, 13
store [r8], r4
add r8, r1, 13
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# scan  |  BuildQuery.ramlang L219
add r8, r1, 1  # PC 1581  fn scan(den, tmp, x, y, d, width)  frame 12
store [r8], r3
# PC 1583  L220  let i = 0;
mov r6, 0
add r8, r1, 8
store [r8], r6
# PC 1586  L221  while (i < d)
add r8, r1, 8
load r6, [r8]
add r8, r1, 6
load r7, [r8]
blt r6, r7, 1592
jmp 1671
# PC 1592  L222  difference(tmp, x, y, i, width);
sub r6, r2, r0
blt r6, 15, 1
store [r0], r1
add r8, r1, 3
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 8
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 15
call r3, 1473  # PC 1617  call difference
add r8, r1, 9
store [r8], r4
# PC 1620  L223  wide_abs(tmp, tmp, width);
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 3
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 4
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 1199  # PC 1637  call wide_abs
add r8, r1, 10
store [r8], r4
# PC 1640  L224  wide_max(den, den, tmp, width);
sub r6, r2, r0
blt r6, 9, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 2
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r1, r0
add r0, r0, 9
call r3, 1272  # PC 1661  call wide_max
add r8, r1, 11
store [r8], r4
# PC 1664  L225  i = i + 1;
add r8, r1, 8
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 8
store [r8], r6
jmp 1586
# PC 1671  L227  return den;
add r8, r1, 2
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# fill_grid  |  BuildQuery.ramlang L231
add r8, r1, 1  # PC 1679  fn fill_grid(buf, den, tmp, x, y, d, width, bits, factor)  frame 16
store [r8], r3
# PC 1681  L232  let i = 0;
mov r6, 0
add r8, r1, 11
store [r8], r6
# PC 1684  L233  while (i < d)
add r8, r1, 11
load r6, [r8]
add r8, r1, 7
load r7, [r8]
blt r6, r7, 1690
jmp 1788
# PC 1690  L234  difference(tmp, x, y, i, width);
sub r6, r2, r0
blt r6, 15, 1
store [r0], r1
add r8, r1, 4
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 11
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 8
load r6, [r8]
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 15
call r3, 1473  # PC 1715  call difference
add r8, r1, 12
store [r8], r4
# PC 1718  L235  wide_linear(tmp, tmp, factor, tmp, 0);
sub r6, r2, r0
blt r6, 16, 1
store [r0], r1
add r8, r1, 4
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 10
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r6, 0
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 16
call r3, 639  # PC 1742  call wide_linear
add r8, r1, 13
store [r8], r4
# PC 1745  L236  store(buf + i, wide_div(tmp, den, bits, width));
add r8, r1, 2
load r6, [r8]
add r8, r1, 11
load r7, [r8]
add r6, r6, r7
add r8, r1, 14
store [r8], r6
sub r6, r2, r0
blt r6, 12, 1
store [r0], r1
add r8, r1, 4
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 9
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 8
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r1, r0
add r0, r0, 12
call r3, 1370  # PC 1773  call wide_div
add r8, r1, 15
store [r8], r4
add r8, r1, 14
load r6, [r8]
add r8, r1, 15
load r7, [r8]
store [r6], r7
# PC 1781  L237  i = i + 1;
add r8, r1, 11
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 11
store [r8], r6
jmp 1684
# PC 1788  L239  return buf;
add r8, r1, 2
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# measure  |  BuildQuery.ramlang L244
add r8, r1, 1  # PC 1796  fn measure(ctx, x, y)  frame 30
store [r8], r3
# PC 1798  L245  let d = load(ctx + 1);
add r8, r1, 2
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 6
store [r8], r6
add r8, r1, 6
load r6, [r8]
load r6, [r6]
add r8, r1, 5
store [r8], r6
# PC 1809  L246  let width = load(ctx + 4);
add r8, r1, 2
load r6, [r8]
mov r7, 4
add r6, r6, r7
add r8, r1, 8
store [r8], r6
add r8, r1, 8
load r6, [r8]
load r6, [r6]
add r8, r1, 7
store [r8], r6
# PC 1820  L247  let bits = 32 * load(ctx + 7);
add r8, r1, 2
load r6, [r8]
mov r7, 7
add r6, r6, r7
add r8, r1, 11
store [r8], r6
add r8, r1, 11
load r6, [r8]
load r6, [r6]
add r8, r1, 10
store [r8], r6
mov r6, 32
add r8, r1, 10
load r7, [r8]
mul r6, r6, r7
add r8, r1, 9
store [r8], r6
# PC 1837  L248  let factor = power(width, bits);
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 7
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 9
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 1850  call power
add r8, r1, 12
store [r8], r4
# PC 1853  L249  let den = ctx + 14;
add r8, r1, 2
load r6, [r8]
mov r7, 14
add r6, r6, r7
add r8, r1, 13
store [r8], r6
# PC 1859  L250  let base = ctx + 19;
add r8, r1, 2
load r6, [r8]
mov r7, 19
add r6, r6, r7
add r8, r1, 14
store [r8], r6
# PC 1865  L251  let tmp = ctx + 24;
add r8, r1, 2
load r6, [r8]
mov r7, 24
add r6, r6, r7
add r8, r1, 15
store [r8], r6
# PC 1871  L252  wide_unit(den, load(ctx + 3), width);
add r8, r1, 2
load r6, [r8]
mov r7, 3
add r6, r6, r7
add r8, r1, 18
store [r8], r6
add r8, r1, 18
load r6, [r8]
load r6, [r6]
add r8, r1, 17
store [r8], r6
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 13
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 17
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 4
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 993  # PC 1899  call wide_unit
add r8, r1, 16
store [r8], r4
# PC 1902  L253  wide_linear(den, den, load(ctx + 13), den, 0);
add r8, r1, 2
load r6, [r8]
mov r7, 13
add r6, r6, r7
add r8, r1, 21
store [r8], r6
add r8, r1, 21
load r6, [r8]
load r6, [r6]
add r8, r1, 20
store [r8], r6
sub r6, r2, r0
blt r6, 16, 1
store [r0], r1
add r8, r1, 13
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 13
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 20
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 13
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r6, 0
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 16
call r3, 639  # PC 1937  call wide_linear
add r8, r1, 19
store [r8], r4
# PC 1940  L254  wide_linear(base, den, factor, den, 0);
sub r6, r2, r0
blt r6, 16, 1
store [r0], r1
add r8, r1, 14
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 13
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 12
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 13
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r6, 0
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 16
call r3, 639  # PC 1964  call wide_linear
add r8, r1, 22
store [r8], r4
# PC 1967  L255  scan(den, tmp, x, y, d, width);
sub r6, r2, r0
blt r6, 12, 1
store [r0], r1
add r8, r1, 13
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 15
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 6
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 7
store [r8], r6
mov r1, r0
add r0, r0, 12
call r3, 1581  # PC 1996  call scan
add r8, r1, 23
store [r8], r4
# PC 1999  L256  let buf = fill_grid(ctx - d, den, tmp, x, y, d, width, bits, factor);
add r8, r1, 2
load r6, [r8]
add r8, r1, 5
load r7, [r8]
sub r6, r6, r7
add r8, r1, 25
store [r8], r6
sub r6, r2, r0
blt r6, 16, 1
store [r0], r1
add r8, r1, 25
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 13
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 15
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 6
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 7
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 8
store [r8], r6
add r8, r1, 9
load r6, [r8]
add r8, r0, 9
store [r8], r6
add r8, r1, 12
load r6, [r8]
add r8, r0, 10
store [r8], r6
mov r1, r0
add r0, r0, 16
call r3, 1679  # PC 2047  call fill_grid
add r8, r1, 24
store [r8], r4
# PC 2050  L257  let value = norm(buf) + d + 1;
sub r6, r2, r0
blt r6, 3, 1
store [r0], r1
add r8, r1, 24
load r6, [r8]
add r8, r0, 2
store [r8], r6
mov r1, r0
add r0, r0, 3
call r3, 71  # PC 2059  call norm
add r8, r1, 28
store [r8], r4
add r8, r1, 28
load r6, [r8]
add r8, r1, 5
load r7, [r8]
add r6, r6, r7
add r8, r1, 27
store [r8], r6
add r8, r1, 27
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 26
store [r8], r6
# PC 2075  L258  return wide_linear(den, den, value, den, 0);
sub r6, r2, r0
blt r6, 16, 1
store [r0], r1
add r8, r1, 13
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 13
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 26
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 13
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r6, 0
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 16
call r3, 639  # PC 2099  call wide_linear
add r8, r1, 29
store [r8], r4
add r8, r1, 29
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# check  |  BuildQuery.ramlang L262
add r8, r1, 1  # PC 2110  fn check(ctx, x, y, multiplier)  frame 12
store [r8], r3
# PC 2112  L263  let dist = measure(ctx, x, y);
sub r6, r2, r0
blt r6, 30, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 4
store [r8], r6
mov r1, r0
add r0, r0, 30
call r3, 1796  # PC 2129  call measure
add r8, r1, 6
store [r8], r4
# PC 2132  L264  let base = ctx + 19;
add r8, r1, 2
load r6, [r8]
mov r7, 19
add r6, r6, r7
add r8, r1, 7
store [r8], r6
# PC 2138  L265  wide_linear(base, base, multiplier, base, 0);
sub r6, r2, r0
blt r6, 16, 1
store [r0], r1
add r8, r1, 7
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r6, 0
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 16
call r3, 639  # PC 2162  call wide_linear
add r8, r1, 8
store [r8], r4
# PC 2165  L266  return wide_ge(base, dist, 1, load(ctx + 4));
add r8, r1, 2
load r6, [r8]
mov r7, 4
add r6, r6, r7
add r8, r1, 11
store [r8], r6
add r8, r1, 11
load r6, [r8]
load r6, [r6]
add r8, r1, 10
store [r8], r6
sub r6, r2, r0
blt r6, 19, 1
store [r0], r1
add r8, r1, 7
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r6, 1
add r8, r0, 4
store [r8], r6
add r8, r1, 10
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r1, r0
add r0, r0, 19
call r3, 1058  # PC 2196  call wide_ge
add r8, r1, 9
store [r8], r4
add r8, r1, 9
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# normalize  |  BuildQuery.ramlang L270
add r8, r1, 1  # PC 2207  fn normalize(ctx, x, y)  frame 10
store [r8], r3
# PC 2209  L271  let dist = measure(ctx, x, y);
sub r6, r2, r0
blt r6, 30, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 4
store [r8], r6
mov r1, r0
add r0, r0, 30
call r3, 1796  # PC 2226  call measure
add r8, r1, 5
store [r8], r4
# PC 2229  L272  return wide_max(dist, ctx + 19, dist, load(ctx + 4));
add r8, r1, 2
load r6, [r8]
mov r7, 19
add r6, r6, r7
add r8, r1, 7
store [r8], r6
add r8, r1, 2
load r6, [r8]
mov r7, 4
add r6, r6, r7
add r8, r1, 9
store [r8], r6
add r8, r1, 9
load r6, [r8]
load r6, [r6]
add r8, r1, 8
store [r8], r6
sub r6, r2, r0
blt r6, 9, 1
store [r0], r1
add r8, r1, 5
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 8
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r1, r0
add r0, r0, 9
call r3, 1272  # PC 2267  call wide_max
add r8, r1, 6
store [r8], r4
add r8, r1, 6
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# nonnegative  |  BuildQuery.ramlang L279
add r8, r1, 1  # PC 2278  fn nonnegative(width, value)  frame 6
store [r8], r3
# PC 2280  L280  if (value < power(width, width - 1))
add r8, r1, 2
load r6, [r8]
mov r7, 1
sub r6, r6, r7
add r8, r1, 5
store [r8], r6
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 2299  call power
add r8, r1, 4
store [r8], r4
add r8, r1, 3
load r6, [r8]
add r8, r1, 4
load r7, [r8]
blt r6, r7, 2308
jmp 2315
# PC 2308  L281  return 1;
mov r4, 1
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
# PC 2315  L283  return 0;
mov r4, 0
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# signed_shift  |  BuildQuery.ramlang L287
add r8, r1, 1  # PC 2322  fn signed_shift(width, value, count)  frame 12
store [r8], r3
# PC 2324  L288  if (nonnegative(width, value) == 1)
sub r6, r2, r0
blt r6, 6, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 6
call r3, 2278  # PC 2337  call nonnegative
add r8, r1, 5
store [r8], r4
add r8, r1, 5
load r6, [r8]
mov r7, 1
beq r6, r7, 2345
jmp 2360
# PC 2345  L289  return value >> count;
add r8, r1, 3
load r6, [r8]
add r8, r1, 4
load r7, [r8]
shr r6, r6, r7
add r8, r1, 6
store [r8], r6
add r8, r1, 6
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
# PC 2360  L291  return 0 - ((0 - value - 1) >> count) - 1;
mov r6, 0
add r8, r1, 3
load r7, [r8]
sub r6, r6, r7
add r8, r1, 11
store [r8], r6
add r8, r1, 11
load r6, [r8]
mov r7, 1
sub r6, r6, r7
add r8, r1, 10
store [r8], r6
add r8, r1, 10
load r6, [r8]
add r8, r1, 4
load r7, [r8]
shr r6, r6, r7
add r8, r1, 9
store [r8], r6
mov r6, 0
add r8, r1, 9
load r7, [r8]
sub r6, r6, r7
add r8, r1, 8
store [r8], r6
add r8, r1, 8
load r6, [r8]
mov r7, 1
sub r6, r6, r7
add r8, r1, 7
store [r8], r6
add r8, r1, 7
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# sample_at  |  BuildQuery.ramlang L296
add r8, r1, 1  # PC 2399  fn sample_at(iter, draw, i, width, u, axis, delta)  frame 22
store [r8], r3
# PC 2401  L297  let j = load(draw + i) % power(width, 10 * u);
add r8, r1, 3
load r6, [r8]
add r8, r1, 4
load r7, [r8]
add r6, r6, r7
add r8, r1, 11
store [r8], r6
add r8, r1, 11
load r6, [r8]
load r6, [r6]
add r8, r1, 10
store [r8], r6
mov r6, 10
add r8, r1, 6
load r7, [r8]
mul r6, r6, r7
add r8, r1, 13
store [r8], r6
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 5
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 13
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 2432  call power
add r8, r1, 12
store [r8], r4
add r8, r1, 10
load r6, [r8]
add r8, r1, 12
load r7, [r8]
mod r6, r6, r7
add r8, r1, 9
store [r8], r6
# PC 2442  L298  let v = load(iter + i) * power(width, 4 * u) + 16 * (j + 1);
add r8, r1, 2
load r6, [r8]
add r8, r1, 4
load r7, [r8]
add r6, r6, r7
add r8, r1, 17
store [r8], r6
add r8, r1, 17
load r6, [r8]
load r6, [r6]
add r8, r1, 16
store [r8], r6
mov r6, 4
add r8, r1, 6
load r7, [r8]
mul r6, r6, r7
add r8, r1, 19
store [r8], r6
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 5
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 19
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 2473  call power
add r8, r1, 18
store [r8], r4
add r8, r1, 16
load r6, [r8]
add r8, r1, 18
load r7, [r8]
mul r6, r6, r7
add r8, r1, 15
store [r8], r6
add r8, r1, 9
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 21
store [r8], r6
mov r6, 16
add r8, r1, 21
load r7, [r8]
mul r6, r6, r7
add r8, r1, 20
store [r8], r6
add r8, r1, 15
load r6, [r8]
add r8, r1, 20
load r7, [r8]
add r6, r6, r7
add r8, r1, 14
store [r8], r6
# PC 2502  L299  if (i == axis)
add r8, r1, 4
load r6, [r8]
add r8, r1, 7
load r7, [r8]
beq r6, r7, 2508
jmp 2515
# PC 2508  L300  v = v + delta;
add r8, r1, 14
load r6, [r8]
add r8, r1, 8
load r7, [r8]
add r6, r6, r7
add r8, r1, 14
store [r8], r6
# PC 2515  L302  return v;
add r8, r1, 14
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# objective_word  |  BuildQuery.ramlang L306
add r8, r1, 1  # PC 2523  fn objective_word(den, tmp, divisor, x, y, i, width, u, level, v, scale)  frame 26
store [r8], r3
# PC 2525  L307  difference(tmp, x, y, i, width);
sub r6, r2, r0
blt r6, 15, 1
store [r0], r1
add r8, r1, 3
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 8
load r6, [r8]
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 15
call r3, 1473  # PC 2550  call difference
add r8, r1, 13
store [r8], r4
# PC 2553  L308  wide_linear(tmp, tmp, power(width, 32 * u), tmp, 0);
mov r6, 32
add r8, r1, 9
load r7, [r8]
mul r6, r6, r7
add r8, r1, 16
store [r8], r6
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 8
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 16
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 2572  call power
add r8, r1, 15
store [r8], r4
sub r6, r2, r0
blt r6, 16, 1
store [r0], r1
add r8, r1, 3
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 15
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r6, 0
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 16
call r3, 639  # PC 2599  call wide_linear
add r8, r1, 14
store [r8], r4
# PC 2602  L309  let weight = v * power(width, level);
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 8
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 10
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 2615  call power
add r8, r1, 18
store [r8], r4
add r8, r1, 11
load r6, [r8]
add r8, r1, 18
load r7, [r8]
mul r6, r6, r7
add r8, r1, 17
store [r8], r6
# PC 2625  L310  wide_linear(tmp, tmp, scale, den, 0 - weight);
mov r6, 0
add r8, r1, 17
load r7, [r8]
sub r6, r6, r7
add r8, r1, 20
store [r8], r6
sub r6, r2, r0
blt r6, 16, 1
store [r0], r1
add r8, r1, 3
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 12
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 2
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 20
load r6, [r8]
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 16
call r3, 639  # PC 2656  call wide_linear
add r8, r1, 19
store [r8], r4
# PC 2659  L311  wide_linear(tmp, tmp, power(width, 31 * u), tmp, 0);
mov r6, 31
add r8, r1, 9
load r7, [r8]
mul r6, r6, r7
add r8, r1, 23
store [r8], r6
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 8
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 23
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 2678  call power
add r8, r1, 22
store [r8], r4
sub r6, r2, r0
blt r6, 16, 1
store [r0], r1
add r8, r1, 3
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 22
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r6, 0
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 16
call r3, 639  # PC 2705  call wide_linear
add r8, r1, 21
store [r8], r4
# PC 2708  L312  return wide_div(tmp, divisor, 32 * u, width);
mov r6, 32
add r8, r1, 9
load r7, [r8]
mul r6, r6, r7
add r8, r1, 25
store [r8], r6
sub r6, r2, r0
blt r6, 12, 1
store [r0], r1
add r8, r1, 3
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 25
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 8
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r1, r0
add r0, r0, 12
call r3, 1370  # PC 2735  call wide_div
add r8, r1, 24
store [r8], r4
add r8, r1, 24
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# objective_reply  |  BuildQuery.ramlang L316
add r8, r1, 1  # PC 2746  fn objective_reply(width, u, value, squares)  frame 18
store [r8], r3
# PC 2748  L317  let r = 512 * power(width, 7 * u) * value + squares + 16 * power(width, 12 * u);
mov r6, 7
add r8, r1, 3
load r7, [r8]
mul r6, r6, r7
add r8, r1, 11
store [r8], r6
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 11
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 2767  call power
add r8, r1, 10
store [r8], r4
mov r6, 512
add r8, r1, 10
load r7, [r8]
mul r6, r6, r7
add r8, r1, 9
store [r8], r6
add r8, r1, 9
load r6, [r8]
add r8, r1, 4
load r7, [r8]
mul r6, r6, r7
add r8, r1, 8
store [r8], r6
add r8, r1, 8
load r6, [r8]
add r8, r1, 5
load r7, [r8]
add r6, r6, r7
add r8, r1, 7
store [r8], r6
mov r6, 12
add r8, r1, 3
load r7, [r8]
mul r6, r6, r7
add r8, r1, 14
store [r8], r6
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 14
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 2809  call power
add r8, r1, 13
store [r8], r4
mov r6, 16
add r8, r1, 13
load r7, [r8]
mul r6, r6, r7
add r8, r1, 12
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r1, 12
load r7, [r8]
add r6, r6, r7
add r8, r1, 6
store [r8], r6
# PC 2825  L318  return signed_shift(width, r, 12 * u + 5);
mov r6, 12
add r8, r1, 3
load r7, [r8]
mul r6, r6, r7
add r8, r1, 17
store [r8], r6
add r8, r1, 17
load r6, [r8]
mov r7, 5
add r6, r6, r7
add r8, r1, 16
store [r8], r6
sub r6, r2, r0
blt r6, 12, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 16
load r6, [r8]
add r8, r0, 4
store [r8], r6
mov r1, r0
add r0, r0, 12
call r3, 2322  # PC 2854  call signed_shift
add r8, r1, 15
store [r8], r4
add r8, r1, 15
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# evaluate_at  |  BuildQuery.ramlang L322
add r8, r1, 1  # PC 2865  fn evaluate_at(ctx, x, y, level, draw, axis, delta)  frame 33
store [r8], r3
# PC 2867  L323  let d = load(ctx + 1);
add r8, r1, 2
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 10
store [r8], r6
add r8, r1, 10
load r6, [r8]
load r6, [r6]
add r8, r1, 9
store [r8], r6
# PC 2878  L324  let width = load(ctx + 4);
add r8, r1, 2
load r6, [r8]
mov r7, 4
add r6, r6, r7
add r8, r1, 12
store [r8], r6
add r8, r1, 12
load r6, [r8]
load r6, [r6]
add r8, r1, 11
store [r8], r6
# PC 2889  L325  let u = load(ctx + 7);
add r8, r1, 2
load r6, [r8]
mov r7, 7
add r6, r6, r7
add r8, r1, 14
store [r8], r6
add r8, r1, 14
load r6, [r8]
load r6, [r6]
add r8, r1, 13
store [r8], r6
# PC 2900  L326  let den = ctx + 14;
add r8, r1, 2
load r6, [r8]
mov r7, 14
add r6, r6, r7
add r8, r1, 15
store [r8], r6
# PC 2906  L327  let divisor = ctx + 19;
add r8, r1, 2
load r6, [r8]
mov r7, 19
add r6, r6, r7
add r8, r1, 16
store [r8], r6
# PC 2912  L328  let tmp = ctx + 24;
add r8, r1, 2
load r6, [r8]
mov r7, 24
add r6, r6, r7
add r8, r1, 17
store [r8], r6
# PC 2918  L329  let iter = ctx - 4 * d;
mov r6, 4
add r8, r1, 9
load r7, [r8]
mul r6, r6, r7
add r8, r1, 19
store [r8], r6
add r8, r1, 2
load r6, [r8]
add r8, r1, 19
load r7, [r8]
sub r6, r6, r7
add r8, r1, 18
store [r8], r6
# PC 2931  L330  let buf = ctx - d;
add r8, r1, 2
load r6, [r8]
add r8, r1, 9
load r7, [r8]
sub r6, r6, r7
add r8, r1, 20
store [r8], r6
# PC 2938  L331  let scale = 16 * power(width, 19 * u);
mov r6, 19
add r8, r1, 13
load r7, [r8]
mul r6, r6, r7
add r8, r1, 23
store [r8], r6
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 11
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 23
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 2957  call power
add r8, r1, 22
store [r8], r4
mov r6, 16
add r8, r1, 22
load r7, [r8]
mul r6, r6, r7
add r8, r1, 21
store [r8], r6
# PC 2966  L332  wide_linear(divisor, den, scale, den, 0);
sub r6, r2, r0
blt r6, 16, 1
store [r0], r1
add r8, r1, 16
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 15
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 21
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 15
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r6, 0
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 16
call r3, 639  # PC 2990  call wide_linear
add r8, r1, 24
store [r8], r4
# PC 2993  L333  let sum = 0;
mov r6, 0
add r8, r1, 25
store [r8], r6
# PC 2996  L334  let i = 0;
mov r6, 0
add r8, r1, 26
store [r8], r6
# PC 2999  L335  while (i < d)
add r8, r1, 26
load r6, [r8]
add r8, r1, 9
load r7, [r8]
blt r6, r7, 3005
jmp 3126
# PC 3005  L336  let v = sample_at(iter, draw, i, width, u, axis, delta);
sub r6, r2, r0
blt r6, 22, 1
store [r0], r1
add r8, r1, 18
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 26
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 11
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 13
load r6, [r8]
add r8, r0, 6
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 7
store [r8], r6
add r8, r1, 8
load r6, [r8]
add r8, r0, 8
store [r8], r6
mov r1, r0
add r0, r0, 22
call r3, 2399  # PC 3038  call sample_at
add r8, r1, 27
store [r8], r4
# PC 3041  L337  sum = sum + v * v;
add r8, r1, 27
load r6, [r8]
add r8, r1, 27
load r7, [r8]
mul r6, r6, r7
add r8, r1, 28
store [r8], r6
add r8, r1, 25
load r6, [r8]
add r8, r1, 28
load r7, [r8]
add r6, r6, r7
add r8, r1, 25
store [r8], r6
# PC 3055  L338  store(buf + i, objective_word(den, tmp, divisor, x, y, i, width, u, level, v, scale));
add r8, r1, 20
load r6, [r8]
add r8, r1, 26
load r7, [r8]
add r6, r6, r7
add r8, r1, 29
store [r8], r6
sub r6, r2, r0
blt r6, 26, 1
store [r0], r1
add r8, r1, 15
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 17
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 16
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 6
store [r8], r6
add r8, r1, 26
load r6, [r8]
add r8, r0, 7
store [r8], r6
add r8, r1, 11
load r6, [r8]
add r8, r0, 8
store [r8], r6
add r8, r1, 13
load r6, [r8]
add r8, r0, 9
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 10
store [r8], r6
add r8, r1, 27
load r6, [r8]
add r8, r0, 11
store [r8], r6
add r8, r1, 21
load r6, [r8]
add r8, r0, 12
store [r8], r6
mov r1, r0
add r0, r0, 26
call r3, 2523  # PC 3111  call objective_word
add r8, r1, 30
store [r8], r4
add r8, r1, 29
load r6, [r8]
add r8, r1, 30
load r7, [r8]
store [r6], r7
# PC 3119  L339  i = i + 1;
add r8, r1, 26
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 26
store [r8], r6
jmp 2999
# PC 3126  L341  return objective_reply(width, u, norm(buf), sum);
sub r6, r2, r0
blt r6, 3, 1
store [r0], r1
add r8, r1, 20
load r6, [r8]
add r8, r0, 2
store [r8], r6
mov r1, r0
add r0, r0, 3
call r3, 71  # PC 3135  call norm
add r8, r1, 32
store [r8], r4
sub r6, r2, r0
blt r6, 18, 1
store [r0], r1
add r8, r1, 11
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 13
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 32
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 25
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r1, r0
add r0, r0, 18
call r3, 2746  # PC 3159  call objective_reply
add r8, r1, 31
store [r8], r4
add r8, r1, 31
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# attempt  |  BuildQuery.ramlang L346
add r8, r1, 1  # PC 3170  fn attempt(ctx, x, y, level, draw)  frame 25
store [r8], r3
# PC 3172  L347  let d = load(ctx + 1);
add r8, r1, 2
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 8
store [r8], r6
add r8, r1, 8
load r6, [r8]
load r6, [r6]
add r8, r1, 7
store [r8], r6
# PC 3183  L348  let width = load(ctx + 4);
add r8, r1, 2
load r6, [r8]
mov r7, 4
add r6, r6, r7
add r8, r1, 10
store [r8], r6
add r8, r1, 10
load r6, [r8]
load r6, [r6]
add r8, r1, 9
store [r8], r6
# PC 3194  L349  let slopes = ctx - 2 * d;
mov r6, 2
add r8, r1, 7
load r7, [r8]
mul r6, r6, r7
add r8, r1, 12
store [r8], r6
add r8, r1, 2
load r6, [r8]
add r8, r1, 12
load r7, [r8]
sub r6, r6, r7
add r8, r1, 11
store [r8], r6
# PC 3207  L350  let center = evaluate_at(ctx, x, y, level, draw, d, 0);
sub r6, r2, r0
blt r6, 33, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r0, 6
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 7
store [r8], r6
mov r6, 0
add r8, r0, 8
store [r8], r6
mov r1, r0
add r0, r0, 33
call r3, 2865  # PC 3239  call evaluate_at
add r8, r1, 13
store [r8], r4
# PC 3242  L351  let ok = 1;
mov r6, 1
add r8, r1, 14
store [r8], r6
# PC 3245  L352  let i = 0;
mov r6, 0
add r8, r1, 15
store [r8], r6
# PC 3248  L353  while (i < d)
add r8, r1, 15
load r6, [r8]
add r8, r1, 7
load r7, [r8]
blt r6, r7, 3254
jmp 3399
# PC 3254  L354  let right = evaluate_at(ctx, x, y, level, draw, i, 16);
sub r6, r2, r0
blt r6, 33, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r0, 6
store [r8], r6
add r8, r1, 15
load r6, [r8]
add r8, r0, 7
store [r8], r6
mov r6, 16
add r8, r0, 8
store [r8], r6
mov r1, r0
add r0, r0, 33
call r3, 2865  # PC 3286  call evaluate_at
add r8, r1, 16
store [r8], r4
# PC 3289  L355  let left = evaluate_at(ctx, x, y, level, draw, i, 0 - 16);
mov r6, 0
mov r7, 16
sub r6, r6, r7
add r8, r1, 18
store [r8], r6
sub r6, r2, r0
blt r6, 33, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r0, 6
store [r8], r6
add r8, r1, 15
load r6, [r8]
add r8, r0, 7
store [r8], r6
add r8, r1, 18
load r6, [r8]
add r8, r0, 8
store [r8], r6
mov r1, r0
add r0, r0, 33
call r3, 2865  # PC 3327  call evaluate_at
add r8, r1, 17
store [r8], r4
# PC 3330  L356  let slope = right - center;
add r8, r1, 16
load r6, [r8]
add r8, r1, 13
load r7, [r8]
sub r6, r6, r7
add r8, r1, 19
store [r8], r6
# PC 3337  L357  store(slopes + i, slope);
add r8, r1, 11
load r6, [r8]
add r8, r1, 15
load r7, [r8]
add r6, r6, r7
add r8, r1, 20
store [r8], r6
add r8, r1, 20
load r6, [r8]
add r8, r1, 19
load r7, [r8]
store [r6], r7
# PC 3349  L358  ok = ok * nonnegative(width, 12 - (slope - (center - left)));
add r8, r1, 13
load r6, [r8]
add r8, r1, 17
load r7, [r8]
sub r6, r6, r7
add r8, r1, 24
store [r8], r6
add r8, r1, 19
load r6, [r8]
add r8, r1, 24
load r7, [r8]
sub r6, r6, r7
add r8, r1, 23
store [r8], r6
mov r6, 12
add r8, r1, 23
load r7, [r8]
sub r6, r6, r7
add r8, r1, 22
store [r8], r6
sub r6, r2, r0
blt r6, 6, 1
store [r0], r1
add r8, r1, 9
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 22
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 6
call r3, 2278  # PC 3382  call nonnegative
add r8, r1, 21
store [r8], r4
add r8, r1, 14
load r6, [r8]
add r8, r1, 21
load r7, [r8]
mul r6, r6, r7
add r8, r1, 14
store [r8], r6
# PC 3392  L359  i = i + 1;
add r8, r1, 15
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 15
store [r8], r6
jmp 3248
# PC 3399  L361  return ok;
add r8, r1, 14
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# retry  |  BuildQuery.ramlang L368
add r8, r1, 1  # PC 3407  fn retry(ctx, x, y, level, draw)  frame 13
store [r8], r3
# PC 3409  L369  let d = load(ctx + 1);
add r8, r1, 2
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 8
store [r8], r6
add r8, r1, 8
load r6, [r8]
load r6, [r6]
add r8, r1, 7
store [r8], r6
# PC 3420  L370  let remaining = 20 * load(ctx + 7);
add r8, r1, 2
load r6, [r8]
mov r7, 7
add r6, r6, r7
add r8, r1, 11
store [r8], r6
add r8, r1, 11
load r6, [r8]
load r6, [r6]
add r8, r1, 10
store [r8], r6
mov r6, 20
add r8, r1, 10
load r7, [r8]
mul r6, r6, r7
add r8, r1, 9
store [r8], r6
# PC 3437  L371  while (remaining != 0)
add r8, r1, 9
load r6, [r8]
mov r7, 0
bne r6, r7, 3442
jmp 3496
# PC 3442  L372  if (attempt(ctx, x, y, level, draw) == 1)
sub r6, r2, r0
blt r6, 25, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 25
call r3, 3170  # PC 3467  call attempt
add r8, r1, 12
store [r8], r4
add r8, r1, 12
load r6, [r8]
mov r7, 1
beq r6, r7, 3475
jmp 3482
# PC 3475  L373  return 1;
mov r4, 1
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
# PC 3482  L375  draw = draw + d;
add r8, r1, 6
load r6, [r8]
add r8, r1, 7
load r7, [r8]
add r6, r6, r7
add r8, r1, 6
store [r8], r6
# PC 3489  L376  remaining = remaining - 1;
add r8, r1, 9
load r6, [r8]
mov r7, 1
sub r6, r6, r7
add r8, r1, 9
store [r8], r6
jmp 3437
# PC 3496  L378  return 0;
mov r4, 0
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# clamp  |  BuildQuery.ramlang L382
add r8, r1, 1  # PC 3503  fn clamp(width, bound, value)  frame 10
store [r8], r3
# PC 3505  L383  if (nonnegative(width, value - bound) == 1)
add r8, r1, 4
load r6, [r8]
add r8, r1, 3
load r7, [r8]
sub r6, r6, r7
add r8, r1, 6
store [r8], r6
sub r6, r2, r0
blt r6, 6, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 6
call r3, 2278  # PC 3525  call nonnegative
add r8, r1, 5
store [r8], r4
add r8, r1, 5
load r6, [r8]
mov r7, 1
beq r6, r7, 3533
jmp 3541
# PC 3533  L384  return bound;
add r8, r1, 3
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
# PC 3541  L386  if (nonnegative(width, value + bound) == 1)
add r8, r1, 4
load r6, [r8]
add r8, r1, 3
load r7, [r8]
add r6, r6, r7
add r8, r1, 8
store [r8], r6
sub r6, r2, r0
blt r6, 6, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 8
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 6
call r3, 2278  # PC 3561  call nonnegative
add r8, r1, 7
store [r8], r4
add r8, r1, 7
load r6, [r8]
mov r7, 1
beq r6, r7, 3569
jmp 3577
# PC 3569  L387  return value;
add r8, r1, 4
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
# PC 3577  L389  return 0 - bound;
mov r6, 0
add r8, r1, 3
load r7, [r8]
sub r6, r6, r7
add r8, r1, 9
store [r8], r6
add r8, r1, 9
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# clear  |  BuildQuery.ramlang L393
add r8, r1, 1  # PC 3591  fn clear(ctx)  frame 12
store [r8], r3
# PC 3593  L394  let d = load(ctx + 1);
add r8, r1, 2
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 4
store [r8], r6
add r8, r1, 4
load r6, [r8]
load r6, [r6]
add r8, r1, 3
store [r8], r6
# PC 3604  L395  let iter = ctx - 4 * d;
mov r6, 4
add r8, r1, 3
load r7, [r8]
mul r6, r6, r7
add r8, r1, 6
store [r8], r6
add r8, r1, 2
load r6, [r8]
add r8, r1, 6
load r7, [r8]
sub r6, r6, r7
add r8, r1, 5
store [r8], r6
# PC 3617  L396  let acc = ctx - 3 * d;
mov r6, 3
add r8, r1, 3
load r7, [r8]
mul r6, r6, r7
add r8, r1, 8
store [r8], r6
add r8, r1, 2
load r6, [r8]
add r8, r1, 8
load r7, [r8]
sub r6, r6, r7
add r8, r1, 7
store [r8], r6
# PC 3630  L397  let i = 0;
mov r6, 0
add r8, r1, 9
store [r8], r6
# PC 3633  L398  while (i < d)
add r8, r1, 9
load r6, [r8]
add r8, r1, 3
load r7, [r8]
blt r6, r7, 3639
jmp 3668
# PC 3639  L399  store(acc + i, 0);
add r8, r1, 7
load r6, [r8]
add r8, r1, 9
load r7, [r8]
add r6, r6, r7
add r8, r1, 10
store [r8], r6
add r8, r1, 10
load r6, [r8]
mov r7, 0
store [r6], r7
# PC 3650  L400  store(iter + i, 0);
add r8, r1, 5
load r6, [r8]
add r8, r1, 9
load r7, [r8]
add r6, r6, r7
add r8, r1, 11
store [r8], r6
add r8, r1, 11
load r6, [r8]
mov r7, 0
store [r6], r7
# PC 3661  L401  i = i + 1;
add r8, r1, 9
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 9
store [r8], r6
jmp 3633
# PC 3668  L403  return 0;
mov r4, 0
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# advance  |  BuildQuery.ramlang L407
add r8, r1, 1  # PC 3675  fn advance(ctx)  frame 30
store [r8], r3
# PC 3677  L408  let d = load(ctx + 1);
add r8, r1, 2
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 4
store [r8], r6
add r8, r1, 4
load r6, [r8]
load r6, [r6]
add r8, r1, 3
store [r8], r6
# PC 3688  L409  let width = load(ctx + 4);
add r8, r1, 2
load r6, [r8]
mov r7, 4
add r6, r6, r7
add r8, r1, 6
store [r8], r6
add r8, r1, 6
load r6, [r8]
load r6, [r6]
add r8, r1, 5
store [r8], r6
# PC 3699  L410  let bound = 32 * power(width, 15 * load(ctx + 7));
add r8, r1, 2
load r6, [r8]
mov r7, 7
add r6, r6, r7
add r8, r1, 11
store [r8], r6
add r8, r1, 11
load r6, [r8]
load r6, [r6]
add r8, r1, 10
store [r8], r6
mov r6, 15
add r8, r1, 10
load r7, [r8]
mul r6, r6, r7
add r8, r1, 9
store [r8], r6
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 5
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 9
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 3729  call power
add r8, r1, 8
store [r8], r4
mov r6, 32
add r8, r1, 8
load r7, [r8]
mul r6, r6, r7
add r8, r1, 7
store [r8], r6
# PC 3738  L411  let iter = ctx - 4 * d;
mov r6, 4
add r8, r1, 3
load r7, [r8]
mul r6, r6, r7
add r8, r1, 13
store [r8], r6
add r8, r1, 2
load r6, [r8]
add r8, r1, 13
load r7, [r8]
sub r6, r6, r7
add r8, r1, 12
store [r8], r6
# PC 3751  L412  let acc = ctx - 3 * d;
mov r6, 3
add r8, r1, 3
load r7, [r8]
mul r6, r6, r7
add r8, r1, 15
store [r8], r6
add r8, r1, 2
load r6, [r8]
add r8, r1, 15
load r7, [r8]
sub r6, r6, r7
add r8, r1, 14
store [r8], r6
# PC 3764  L413  let slopes = ctx - 2 * d;
mov r6, 2
add r8, r1, 3
load r7, [r8]
mul r6, r6, r7
add r8, r1, 17
store [r8], r6
add r8, r1, 2
load r6, [r8]
add r8, r1, 17
load r7, [r8]
sub r6, r6, r7
add r8, r1, 16
store [r8], r6
# PC 3777  L414  let i = 0;
mov r6, 0
add r8, r1, 18
store [r8], r6
# PC 3780  L415  while (i < d)
add r8, r1, 18
load r6, [r8]
add r8, r1, 3
load r7, [r8]
blt r6, r7, 3786
jmp 3887
# PC 3786  L416  let value = load(iter + i);
add r8, r1, 12
load r6, [r8]
add r8, r1, 18
load r7, [r8]
add r6, r6, r7
add r8, r1, 20
store [r8], r6
add r8, r1, 20
load r6, [r8]
load r6, [r6]
add r8, r1, 19
store [r8], r6
# PC 3798  L417  store(acc + i, load(acc + i) + value);
add r8, r1, 14
load r6, [r8]
add r8, r1, 18
load r7, [r8]
add r6, r6, r7
add r8, r1, 21
store [r8], r6
add r8, r1, 14
load r6, [r8]
add r8, r1, 18
load r7, [r8]
add r6, r6, r7
add r8, r1, 24
store [r8], r6
add r8, r1, 24
load r6, [r8]
load r6, [r6]
add r8, r1, 23
store [r8], r6
add r8, r1, 23
load r6, [r8]
add r8, r1, 19
load r7, [r8]
add r6, r6, r7
add r8, r1, 22
store [r8], r6
add r8, r1, 21
load r6, [r8]
add r8, r1, 22
load r7, [r8]
store [r6], r7
# PC 3829  L418  store(iter + i, clamp(width, bound, value - load(slopes + i)));
add r8, r1, 12
load r6, [r8]
add r8, r1, 18
load r7, [r8]
add r6, r6, r7
add r8, r1, 25
store [r8], r6
add r8, r1, 16
load r6, [r8]
add r8, r1, 18
load r7, [r8]
add r6, r6, r7
add r8, r1, 29
store [r8], r6
add r8, r1, 29
load r6, [r8]
load r6, [r6]
add r8, r1, 28
store [r8], r6
add r8, r1, 19
load r6, [r8]
add r8, r1, 28
load r7, [r8]
sub r6, r6, r7
add r8, r1, 27
store [r8], r6
sub r6, r2, r0
blt r6, 10, 1
store [r0], r1
add r8, r1, 5
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 27
load r6, [r8]
add r8, r0, 4
store [r8], r6
mov r1, r0
add r0, r0, 10
call r3, 3503  # PC 3872  call clamp
add r8, r1, 26
store [r8], r4
add r8, r1, 25
load r6, [r8]
add r8, r1, 26
load r7, [r8]
store [r6], r7
# PC 3880  L419  i = i + 1;
add r8, r1, 18
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 18
store [r8], r6
jmp 3780
# PC 3887  L421  return 0;
mov r4, 0
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# solve  |  BuildQuery.ramlang L426
add r8, r1, 1  # PC 3894  fn solve(ctx, x, y, level, tape, rounds, stride)  frame 12
store [r8], r3
# PC 3896  L427  clear(ctx);
sub r6, r2, r0
blt r6, 12, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
mov r1, r0
add r0, r0, 12
call r3, 3591  # PC 3905  call clear
add r8, r1, 9
store [r8], r4
# PC 3908  L428  while (rounds != 0)
add r8, r1, 7
load r6, [r8]
mov r7, 0
bne r6, r7, 3913
jmp 3979
# PC 3913  L429  if (retry(ctx, x, y, level, tape) == 0)
sub r6, r2, r0
blt r6, 13, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 13
call r3, 3407  # PC 3938  call retry
add r8, r1, 10
store [r8], r4
add r8, r1, 10
load r6, [r8]
mov r7, 0
beq r6, r7, 3946
jmp 3953
# PC 3946  L430  return 0;
mov r4, 0
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
# PC 3953  L432  advance(ctx);
sub r6, r2, r0
blt r6, 30, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
mov r1, r0
add r0, r0, 30
call r3, 3675  # PC 3962  call advance
add r8, r1, 11
store [r8], r4
# PC 3965  L433  tape = tape + stride;
add r8, r1, 6
load r6, [r8]
add r8, r1, 8
load r7, [r8]
add r6, r6, r7
add r8, r1, 6
store [r8], r6
# PC 3972  L434  rounds = rounds - 1;
add r8, r1, 7
load r6, [r8]
mov r7, 1
sub r6, r6, r7
add r8, r1, 7
store [r8], r6
jmp 3908
# PC 3979  L436  return 1;
mov r4, 1
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# mark  |  BuildQuery.ramlang L440
add r8, r1, 1  # PC 3986  fn mark(width, bins, square, value, threshold)  frame 20
store [r8], r3
# PC 3988  L441  let magnitude = value;
add r8, r1, 5
load r6, [r8]
add r8, r1, 7
store [r8], r6
# PC 3992  L442  if (nonnegative(width, value) == 0)
sub r6, r2, r0
blt r6, 6, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 6
call r3, 2278  # PC 4005  call nonnegative
add r8, r1, 8
store [r8], r4
add r8, r1, 8
load r6, [r8]
mov r7, 0
beq r6, r7, 4013
jmp 4019
# PC 4013  L443  magnitude = 0 - value;
mov r6, 0
add r8, r1, 5
load r7, [r8]
sub r6, r6, r7
add r8, r1, 7
store [r8], r6
# PC 4019  L445  let offset = 8 * square;
mov r6, 8
add r8, r1, 4
load r7, [r8]
mul r6, r6, r7
add r8, r1, 9
store [r8], r6
# PC 4025  L446  let lhs = bins * (value * magnitude + offset) + offset;
add r8, r1, 5
load r6, [r8]
add r8, r1, 7
load r7, [r8]
mul r6, r6, r7
add r8, r1, 13
store [r8], r6
add r8, r1, 13
load r6, [r8]
add r8, r1, 9
load r7, [r8]
add r6, r6, r7
add r8, r1, 12
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r1, 12
load r7, [r8]
mul r6, r6, r7
add r8, r1, 11
store [r8], r6
add r8, r1, 11
load r6, [r8]
add r8, r1, 9
load r7, [r8]
add r6, r6, r7
add r8, r1, 10
store [r8], r6
# PC 4053  L447  let rhs = (threshold + 1) * (16 * square);
add r8, r1, 6
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 15
store [r8], r6
mov r6, 16
add r8, r1, 4
load r7, [r8]
mul r6, r6, r7
add r8, r1, 16
store [r8], r6
add r8, r1, 15
load r6, [r8]
add r8, r1, 16
load r7, [r8]
mul r6, r6, r7
add r8, r1, 14
store [r8], r6
# PC 4072  L448  if (nonnegative(width, lhs - rhs) == 1)
add r8, r1, 10
load r6, [r8]
add r8, r1, 14
load r7, [r8]
sub r6, r6, r7
add r8, r1, 18
store [r8], r6
sub r6, r2, r0
blt r6, 6, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 18
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 6
call r3, 2278  # PC 4092  call nonnegative
add r8, r1, 17
store [r8], r4
add r8, r1, 17
load r6, [r8]
mov r7, 1
beq r6, r7, 4100
jmp 4113
# PC 4100  L449  return 0 - 1;
mov r6, 0
mov r7, 1
sub r6, r6, r7
add r8, r1, 19
store [r8], r6
add r8, r1, 19
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
# PC 4113  L451  return 1;
mov r4, 1
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# marks  |  BuildQuery.ramlang L456
add r8, r1, 1  # PC 4120  fn marks(ctx, thresholds, use_acc)  frame 28
store [r8], r3
# PC 4122  L457  let d = load(ctx + 1);
add r8, r1, 2
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 6
store [r8], r6
add r8, r1, 6
load r6, [r8]
load r6, [r6]
add r8, r1, 5
store [r8], r6
# PC 4133  L458  let width = load(ctx + 4);
add r8, r1, 2
load r6, [r8]
mov r7, 4
add r6, r6, r7
add r8, r1, 8
store [r8], r6
add r8, r1, 8
load r6, [r8]
load r6, [r6]
add r8, r1, 7
store [r8], r6
# PC 4144  L459  let u = load(ctx + 7);
add r8, r1, 2
load r6, [r8]
mov r7, 7
add r6, r6, r7
add r8, r1, 10
store [r8], r6
add r8, r1, 10
load r6, [r8]
load r6, [r6]
add r8, r1, 9
store [r8], r6
# PC 4155  L460  let acc = ctx - 3 * d;
mov r6, 3
add r8, r1, 5
load r7, [r8]
mul r6, r6, r7
add r8, r1, 12
store [r8], r6
add r8, r1, 2
load r6, [r8]
add r8, r1, 12
load r7, [r8]
sub r6, r6, r7
add r8, r1, 11
store [r8], r6
# PC 4168  L461  let bins = power(width, 4 * u);
mov r6, 4
add r8, r1, 9
load r7, [r8]
mul r6, r6, r7
add r8, r1, 14
store [r8], r6
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 7
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 14
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 4187  call power
add r8, r1, 13
store [r8], r4
# PC 4190  L462  let q = 16 * power(width, 29 * u);
mov r6, 29
add r8, r1, 9
load r7, [r8]
mul r6, r6, r7
add r8, r1, 17
store [r8], r6
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 7
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 17
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 4209  call power
add r8, r1, 16
store [r8], r4
mov r6, 16
add r8, r1, 16
load r7, [r8]
mul r6, r6, r7
add r8, r1, 15
store [r8], r6
# PC 4218  L463  let parity = 1;
mov r6, 1
add r8, r1, 18
store [r8], r6
# PC 4221  L464  let i = 0;
mov r6, 0
add r8, r1, 19
store [r8], r6
# PC 4224  L465  while (i < d)
add r8, r1, 19
load r6, [r8]
add r8, r1, 5
load r7, [r8]
blt r6, r7, 4230
jmp 4317
# PC 4230  L466  let value = use_acc * load(acc + i);
add r8, r1, 11
load r6, [r8]
add r8, r1, 19
load r7, [r8]
add r6, r6, r7
add r8, r1, 22
store [r8], r6
add r8, r1, 22
load r6, [r8]
load r6, [r6]
add r8, r1, 21
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r1, 21
load r7, [r8]
mul r6, r6, r7
add r8, r1, 20
store [r8], r6
# PC 4249  L467  let cut = load(thresholds + i) % bins;
add r8, r1, 3
load r6, [r8]
add r8, r1, 19
load r7, [r8]
add r6, r6, r7
add r8, r1, 25
store [r8], r6
add r8, r1, 25
load r6, [r8]
load r6, [r6]
add r8, r1, 24
store [r8], r6
add r8, r1, 24
load r6, [r8]
add r8, r1, 13
load r7, [r8]
mod r6, r6, r7
add r8, r1, 23
store [r8], r6
# PC 4268  L468  parity = parity * mark(width, bins, q * q, value, cut);
add r8, r1, 15
load r6, [r8]
add r8, r1, 15
load r7, [r8]
mul r6, r6, r7
add r8, r1, 27
store [r8], r6
sub r6, r2, r0
blt r6, 20, 1
store [r0], r1
add r8, r1, 7
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 13
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 27
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 20
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 23
load r6, [r8]
add r8, r0, 6
store [r8], r6
mov r1, r0
add r0, r0, 20
call r3, 3986  # PC 4300  call mark
add r8, r1, 26
store [r8], r4
add r8, r1, 18
load r6, [r8]
add r8, r1, 26
load r7, [r8]
mul r6, r6, r7
add r8, r1, 18
store [r8], r6
# PC 4310  L469  i = i + 1;
add r8, r1, 19
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 19
store [r8], r6
jmp 4224
# PC 4317  L471  return parity;
add r8, r1, 18
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# paint  |  BuildQuery.ramlang L477
add r8, r1, 1  # PC 4325  fn paint(ctx, x, y, seed)  frame 34
store [r8], r3
# PC 4327  L478  normalize(ctx, x, y);
sub r6, r2, r0
blt r6, 10, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 4
store [r8], r6
mov r1, r0
add r0, r0, 10
call r3, 2207  # PC 4344  call normalize
add r8, r1, 6
store [r8], r4
# PC 4347  L479  let d = load(ctx + 1);
add r8, r1, 2
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 8
store [r8], r6
add r8, r1, 8
load r6, [r8]
load r6, [r6]
add r8, r1, 7
store [r8], r6
# PC 4358  L480  let width = load(ctx + 4);
add r8, r1, 2
load r6, [r8]
mov r7, 4
add r6, r6, r7
add r8, r1, 10
store [r8], r6
add r8, r1, 10
load r6, [r8]
load r6, [r6]
add r8, r1, 9
store [r8], r6
# PC 4369  L481  let levels = load(ctx + 6);
add r8, r1, 2
load r6, [r8]
mov r7, 6
add r6, r6, r7
add r8, r1, 12
store [r8], r6
add r8, r1, 12
load r6, [r8]
load r6, [r6]
add r8, r1, 11
store [r8], r6
# PC 4380  L482  let u = load(ctx + 7);
add r8, r1, 2
load r6, [r8]
mov r7, 7
add r6, r6, r7
add r8, r1, 14
store [r8], r6
add r8, r1, 14
load r6, [r8]
load r6, [r6]
add r8, r1, 13
store [r8], r6
# PC 4391  L483  let rounds = power(width, 14 * u);
mov r6, 14
add r8, r1, 13
load r7, [r8]
mul r6, r6, r7
add r8, r1, 16
store [r8], r6
sub r6, r2, r0
blt r6, 8, 1
store [r0], r1
add r8, r1, 9
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 16
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 8
call r3, 150  # PC 4410  call power
add r8, r1, 15
store [r8], r4
# PC 4413  L484  let stride = 20 * u * d;
mov r6, 20
add r8, r1, 13
load r7, [r8]
mul r6, r6, r7
add r8, r1, 18
store [r8], r6
add r8, r1, 18
load r6, [r8]
add r8, r1, 7
load r7, [r8]
mul r6, r6, r7
add r8, r1, 17
store [r8], r6
# PC 4426  L485  let span = rounds * stride;
add r8, r1, 15
load r6, [r8]
add r8, r1, 17
load r7, [r8]
mul r6, r6, r7
add r8, r1, 19
store [r8], r6
# PC 4433  L486  let thresholds = seed + levels * span;
add r8, r1, 11
load r6, [r8]
add r8, r1, 19
load r7, [r8]
mul r6, r6, r7
add r8, r1, 21
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r1, 21
load r7, [r8]
add r6, r6, r7
add r8, r1, 20
store [r8], r6
# PC 4447  L487  let parity = 1;
mov r6, 1
add r8, r1, 22
store [r8], r6
# PC 4450  L488  let fallback = 1;
mov r6, 1
add r8, r1, 23
store [r8], r6
# PC 4453  L489  let ok = 1;
mov r6, 1
add r8, r1, 24
store [r8], r6
# PC 4456  L490  let level = 0;
mov r6, 0
add r8, r1, 25
store [r8], r6
# PC 4459  L491  while (level < levels)
add r8, r1, 25
load r6, [r8]
add r8, r1, 11
load r7, [r8]
blt r6, r7, 4465
jmp 4596
# PC 4465  L492  let solved = solve(ctx, x, y, level, seed + span * level, rounds, stride);
add r8, r1, 19
load r6, [r8]
add r8, r1, 25
load r7, [r8]
mul r6, r6, r7
add r8, r1, 28
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r1, 28
load r7, [r8]
add r6, r6, r7
add r8, r1, 27
store [r8], r6
sub r6, r2, r0
blt r6, 12, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 25
load r6, [r8]
add r8, r0, 5
store [r8], r6
add r8, r1, 27
load r6, [r8]
add r8, r0, 6
store [r8], r6
add r8, r1, 15
load r6, [r8]
add r8, r0, 7
store [r8], r6
add r8, r1, 17
load r6, [r8]
add r8, r0, 8
store [r8], r6
mov r1, r0
add r0, r0, 12
call r3, 3894  # PC 4512  call solve
add r8, r1, 26
store [r8], r4
# PC 4515  L493  let cuts = thresholds + d * level;
add r8, r1, 7
load r6, [r8]
add r8, r1, 25
load r7, [r8]
mul r6, r6, r7
add r8, r1, 30
store [r8], r6
add r8, r1, 20
load r6, [r8]
add r8, r1, 30
load r7, [r8]
add r6, r6, r7
add r8, r1, 29
store [r8], r6
# PC 4529  L494  parity = parity * marks(ctx, cuts, solved);
sub r6, r2, r0
blt r6, 28, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 29
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 26
load r6, [r8]
add r8, r0, 4
store [r8], r6
mov r1, r0
add r0, r0, 28
call r3, 4120  # PC 4546  call marks
add r8, r1, 31
store [r8], r4
add r8, r1, 22
load r6, [r8]
add r8, r1, 31
load r7, [r8]
mul r6, r6, r7
add r8, r1, 22
store [r8], r6
# PC 4556  L495  fallback = fallback * marks(ctx, cuts, 0);
sub r6, r2, r0
blt r6, 28, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 29
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r6, 0
add r8, r0, 4
store [r8], r6
mov r1, r0
add r0, r0, 28
call r3, 4120  # PC 4572  call marks
add r8, r1, 32
store [r8], r4
add r8, r1, 23
load r6, [r8]
add r8, r1, 32
load r7, [r8]
mul r6, r6, r7
add r8, r1, 23
store [r8], r6
# PC 4582  L496  ok = ok * solved;
add r8, r1, 24
load r6, [r8]
add r8, r1, 26
load r7, [r8]
mul r6, r6, r7
add r8, r1, 24
store [r8], r6
# PC 4589  L497  level = level + 1;
add r8, r1, 25
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 25
store [r8], r6
jmp 4459
# PC 4596  L499  if (ok == 0)
add r8, r1, 24
load r6, [r8]
mov r7, 0
beq r6, r7, 4601
jmp 4605
# PC 4601  L500  parity = fallback;
add r8, r1, 23
load r6, [r8]
add r8, r1, 22
store [r8], r6
# PC 4605  L502  return nonnegative(width, parity);
sub r6, r2, r0
blt r6, 6, 1
store [r0], r1
add r8, r1, 9
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 22
load r6, [r8]
add r8, r0, 3
store [r8], r6
mov r1, r0
add r0, r0, 6
call r3, 2278  # PC 4618  call nonnegative
add r8, r1, 33
store [r8], r4
add r8, r1, 33
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# Query routines
# --------------

# search  |  BuildQuery.ramlang L726
add r8, r1, 1  # PC 4629  fn search(ctx, query, node)  frame 20
store [r8], r3
# PC 4631  L727  let size = 4 * load(ctx + 1);
add r8, r1, 2
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 7
store [r8], r6
add r8, r1, 7
load r6, [r8]
load r6, [r6]
add r8, r1, 6
store [r8], r6
mov r6, 4
add r8, r1, 6
load r7, [r8]
mul r6, r6, r7
add r8, r1, 5
store [r8], r6
# PC 4648  L728  let stride = 3 + load(ctx + 11);
add r8, r1, 2
load r6, [r8]
mov r7, 11
add r6, r6, r7
add r8, r1, 10
store [r8], r6
add r8, r1, 10
load r6, [r8]
load r6, [r6]
add r8, r1, 9
store [r8], r6
mov r6, 3
add r8, r1, 9
load r7, [r8]
add r6, r6, r7
add r8, r1, 8
store [r8], r6
# PC 4665  L729  while (1 == 1)
mov r6, 1
mov r7, 1
beq r6, r7, 4669
jmp 4824
# PC 4669  L730  let tag = load(node);
add r8, r1, 4
load r6, [r8]
load r6, [r6]
add r8, r1, 11
store [r8], r6
# PC 4674  L731  if (tag == 0)
add r8, r1, 11
load r6, [r8]
mov r7, 0
beq r6, r7, 4679
jmp 4686
# PC 4679  L732  return 0;
mov r4, 0
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
# PC 4686  L734  let id = load(node + 1);
add r8, r1, 4
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 13
store [r8], r6
add r8, r1, 13
load r6, [r8]
load r6, [r6]
add r8, r1, 12
store [r8], r6
# PC 4697  L735  let point = size * id;
add r8, r1, 5
load r6, [r8]
add r8, r1, 12
load r7, [r8]
mul r6, r6, r7
add r8, r1, 14
store [r8], r6
# PC 4704  L736  if (tag == 3)
add r8, r1, 11
load r6, [r8]
mov r7, 3
beq r6, r7, 4770
# PC 4708  L743  if (check(ctx, query, point, 5) == 1)
sub r6, r2, r0
blt r6, 12, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 14
load r6, [r8]
add r8, r0, 4
store [r8], r6
mov r6, 5
add r8, r0, 5
store [r8], r6
mov r1, r0
add r0, r0, 12
call r3, 2110  # PC 4728  call check
add r8, r1, 18
store [r8], r4
add r8, r1, 18
load r6, [r8]
mov r7, 1
beq r6, r7, 4736
jmp 4750
# PC 4736  L744  return id + 1;
add r8, r1, 12
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 19
store [r8], r6
add r8, r1, 19
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
# PC 4750  L746  if (tag == 1)
add r8, r1, 11
load r6, [r8]
mov r7, 1
beq r6, r7, 4755
jmp 4762
# PC 4755  L747  return 0;
mov r4, 0
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
# PC 4762  L749  node = node + stride;
add r8, r1, 4
load r6, [r8]
add r8, r1, 8
load r7, [r8]
add r6, r6, r7
add r8, r1, 4
store [r8], r6
jmp 4823
# PC 4770  L737  if (paint(ctx, query, point, node + 3) == 1)
add r8, r1, 4
load r6, [r8]
mov r7, 3
add r6, r6, r7
add r8, r1, 16
store [r8], r6
sub r6, r2, r0
blt r6, 34, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 14
load r6, [r8]
add r8, r0, 4
store [r8], r6
add r8, r1, 16
load r6, [r8]
add r8, r0, 5
store [r8], r6
mov r1, r0
add r0, r0, 34
call r3, 4325  # PC 4797  call paint
add r8, r1, 15
store [r8], r4
add r8, r1, 15
load r6, [r8]
mov r7, 1
beq r6, r7, 4812
# PC 4804  L740  node = node + stride;
add r8, r1, 4
load r6, [r8]
add r8, r1, 8
load r7, [r8]
add r6, r6, r7
add r8, r1, 4
store [r8], r6
jmp 4823
# PC 4812  L738  node = load(node + 2);
add r8, r1, 4
load r6, [r8]
mov r7, 2
add r6, r6, r7
add r8, r1, 17
store [r8], r6
add r8, r1, 17
load r6, [r8]
load r6, [r6]
add r8, r1, 4
store [r8], r6
# PC 4823  Repeat the loop.
jmp 4665
# PC 4824  L752  return 0;
mov r4, 0
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# lookup  |  BuildQuery.ramlang L756
add r8, r1, 1  # PC 4831  fn lookup(ctx, point, root)  frame 10
store [r8], r3
# PC 4833  L757  let count = load(ctx + 9);
add r8, r1, 2
load r6, [r8]
mov r7, 9
add r6, r6, r7
add r8, r1, 6
store [r8], r6
add r8, r1, 6
load r6, [r8]
load r6, [r6]
add r8, r1, 5
store [r8], r6
# PC 4844  L758  let span = load(ctx + 12);
add r8, r1, 2
load r6, [r8]
mov r7, 12
add r6, r6, r7
add r8, r1, 8
store [r8], r6
add r8, r1, 8
load r6, [r8]
load r6, [r6]
add r8, r1, 7
store [r8], r6
# PC 4855  L759  while (count != 0)
add r8, r1, 5
load r6, [r8]
mov r7, 0
bne r6, r7, 4860
jmp 4907
# PC 4860  L760  let hit = search(ctx, point, root);
sub r6, r2, r0
blt r6, 20, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r0, 4
store [r8], r6
mov r1, r0
add r0, r0, 20
call r3, 4629  # PC 4877  call search
add r8, r1, 9
store [r8], r4
# PC 4880  L761  if (hit != 0)
add r8, r1, 9
load r6, [r8]
mov r7, 0
bne r6, r7, 4885
jmp 4893
# PC 4885  L762  return hit;
add r8, r1, 9
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
# PC 4893  L764  root = root + span;
add r8, r1, 4
load r6, [r8]
add r8, r1, 7
load r7, [r8]
add r6, r6, r7
add r8, r1, 4
store [r8], r6
# PC 4900  L765  count = count - 1;
add r8, r1, 5
load r6, [r8]
mov r7, 1
sub r6, r6, r7
add r8, r1, 5
store [r8], r6
jmp 4855
# PC 4907  L767  return 0;
mov r4, 0
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# query  |  BuildQuery.ramlang L772
add r8, r1, 1  # PC 4914  fn query(ctx)  frame 10
store [r8], r3
# PC 4916  L773  let point = retained_size(ctx);
sub r6, r2, r0
blt r6, 57, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
mov r1, r0
add r0, r0, 57
call r3, 185  # PC 4925  call retained_size
add r8, r1, 3
store [r8], r4
# PC 4928  L774  return lookup(ctx, point, 4 * load(ctx + 1) * load(ctx));
add r8, r1, 2
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 8
store [r8], r6
add r8, r1, 8
load r6, [r8]
load r6, [r6]
add r8, r1, 7
store [r8], r6
mov r6, 4
add r8, r1, 7
load r7, [r8]
mul r6, r6, r7
add r8, r1, 6
store [r8], r6
add r8, r1, 2
load r6, [r8]
load r6, [r6]
add r8, r1, 9
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r1, 9
load r7, [r8]
mul r6, r6, r7
add r8, r1, 5
store [r8], r6
sub r6, r2, r0
blt r6, 10, 1
store [r0], r1
add r8, r1, 2
load r6, [r8]
add r8, r0, 2
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r0, 3
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r0, 4
store [r8], r6
mov r1, r0
add r0, r0, 10
call r3, 4831  # PC 4974  call lookup
add r8, r1, 4
store [r8], r4
add r8, r1, 4
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3

# Query entry adapter
# -------------------

# Place the context at K + 8*d, beyond the query and four work vectors.
mul r8, 4, r1  # PC 4985  Prepare context
add r11, r5, r8
add r11, r11, r8
add r8, r11, 5
store [r8], r5
add r8, r11, 4
store [r8], r4
add r8, r11, 3
store [r8], r3
add r8, r11, 2
store [r8], r2
add r8, r11, 1
store [r8], r1
add r8, r11, 0
store [r8], r0
# Set up the stack at ctx + 256 and pass ctx to query.
mov r12, r11  # PC 5000  Reserve 244 stack words
add r0, r11, 256
add r2, r0, 244
mov r5, 0
mov r1, 0
sub r6, r2, r0
blt r6, 10, 1
store [r0], r1
add r8, r0, 2
store [r8], r12
mov r1, r0
add r0, r0, 10
call r3, 4914  # PC 5012  call query
# PC 5013  Return the one-based ID or zero.
mov r0, r4
halt  # PC 5014  Success. Result in r0
