jmp 6234  # PC 0  Build entry. r0..r5 = n, d, k, B, w, kept
mov r5, 2  # PC 1  Stack exhaustion
halt
add r8, r1, 1  # PC 3  fn carry(x, y, width)  frame 14
store [r8], r3
add r8, r1, 4
load r6, [r8]
mov r7, 1
shr r6, r6, r7
add r8, r1, 5
store [r8], r6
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
add r8, r1, 1  # PC 71  fn norm(buffer)  frame 3
store [r8], r3
mov r10, r0
add r8, r1, 2
load r0, [r8]
norm  # PC 76  Signed norm port. r0 = vector address on entry, signed reply on return
mov r4, r0
mov r0, r10
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
add r8, r1, 1  # PC 85  fn count_digits(x, shift)  frame 5
store [r8], r3
mov r6, 0
add r8, r1, 4
store [r8], r6
add r8, r1, 2
load r6, [r8]
mov r7, 0
bne r6, r7, 95
jmp 109
add r8, r1, 2
load r6, [r8]
add r8, r1, 3
load r7, [r8]
shr r6, r6, r7
add r8, r1, 2
store [r8], r6
add r8, r1, 4
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 4
store [r8], r6
jmp 90
add r8, r1, 4
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
add r8, r1, 1  # PC 117  fn quotient(x, k)  frame 5
store [r8], r3
mov r6, 0
add r8, r1, 4
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r1, 2
load r7, [r8]
ble r6, r7, 128
jmp 142
add r8, r1, 2
load r6, [r8]
add r8, r1, 3
load r7, [r8]
sub r6, r6, r7
add r8, r1, 2
store [r8], r6
add r8, r1, 4
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 4
store [r8], r6
jmp 122
add r8, r1, 4
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
add r8, r1, 1  # PC 150  fn power(width, exponent)  frame 8
store [r8], r3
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
add r8, r1, 1  # PC 185  fn retained_size(ctx)  frame 57
store [r8], r3
add r8, r1, 2
load r6, [r8]
load r6, [r6]
add r8, r1, 3
store [r8], r6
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
add r8, r1, 41
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
add r8, r1, 1  # PC 639  fn wide_linear(out, x, a, y, b)  frame 16
store [r8], r3
mov r6, 0
add r8, r1, 7
store [r8], r6
add r8, r1, 7
load r6, [r8]
mov r7, 5
blt r6, r7, 649
jmp 713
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
add r8, r1, 7
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 7
store [r8], r6
jmp 644
add r8, r1, 2
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
add r8, r1, 1  # PC 721  fn wide_split(out, a, b, c, width)  frame 23
store [r8], r3
add r8, r1, 6
load r6, [r8]
mov r7, 1
shr r6, r6, r7
add r8, r1, 7
store [r8], r6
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
add r8, r1, 2
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
add r8, r1, 1  # PC 880  fn wide_input(out, ptr, width)  frame 15
store [r8], r3
add r8, r1, 3
load r6, [r8]
load r6, [r6]
add r8, r1, 5
store [r8], r6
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
add r8, r1, 5
load r6, [r8]
mov r7, 0
bne r6, r7, 953
jmp 985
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
add r8, r1, 2
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
add r8, r1, 1  # PC 993  fn wide_unit(out, precision, width)  frame 8
store [r8], r3
mov r6, 0
add r8, r1, 5
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r1, 4
load r7, [r8]
beq r6, r7, 1004
jmp 1007
mov r6, 1
add r8, r1, 5
store [r8], r6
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
add r8, r1, 1  # PC 1058  fn wide_ge(x, y, factor, width)  frame 19
store [r8], r3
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
mov r6, 1
add r8, r1, 10
store [r8], r6
add r8, r1, 10
load r6, [r8]
mov r7, 5
blt r6, r7, 1092
jmp 1157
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
add r8, r1, 10
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 10
store [r8], r6
jmp 1087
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
mov r4, 1
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
mov r4, 0
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
add r8, r1, 1  # PC 1199  fn wide_abs(out, x, width)  frame 8
store [r8], r3
mov r6, 1
add r8, r1, 5
store [r8], r6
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
mov r6, 0
mov r7, 1
sub r6, r6, r7
add r8, r1, 5
store [r8], r6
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
add r8, r1, 1  # PC 1272  fn wide_max(out, x, y, width)  frame 9
store [r8], r3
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
add r8, r1, 1  # PC 1370  fn wide_div(x, den, bits, width)  frame 12
store [r8], r3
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
mov r6, 0
add r8, r1, 6
load r7, [r8]
sub r6, r6, r7
add r8, r1, 7
store [r8], r6
add r8, r1, 6
load r6, [r8]
add r8, r1, 6
load r7, [r8]
add r6, r6, r7
add r8, r1, 8
store [r8], r6
add r8, r1, 4
load r6, [r8]
mov r7, 2
add r6, r6, r7
add r8, r1, 9
store [r8], r6
add r8, r1, 9
load r6, [r8]
mov r7, 0
bne r6, r7, 1412
jmp 1465
add r8, r1, 7
load r6, [r8]
add r8, r1, 8
load r7, [r8]
add r6, r6, r7
add r8, r1, 10
store [r8], r6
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
add r8, r1, 10
load r6, [r8]
add r8, r1, 7
store [r8], r6
add r8, r1, 8
load r6, [r8]
mov r7, 1
shr r6, r6, r7
add r8, r1, 8
store [r8], r6
add r8, r1, 9
load r6, [r8]
mov r7, 1
sub r6, r6, r7
add r8, r1, 9
store [r8], r6
jmp 1407
add r8, r1, 7
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
add r8, r1, 1  # PC 1473  fn difference(tmp, x, y, i, width)  frame 15
store [r8], r3
mov r6, 4
add r8, r1, 5
load r7, [r8]
mul r6, r6, r7
add r8, r1, 7
store [r8], r6
add r8, r1, 2
load r6, [r8]
mov r7, 5
add r6, r6, r7
add r8, r1, 8
store [r8], r6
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
add r8, r1, 1  # PC 1581  fn scan(den, tmp, x, y, d, width)  frame 12
store [r8], r3
mov r6, 0
add r8, r1, 8
store [r8], r6
add r8, r1, 8
load r6, [r8]
add r8, r1, 6
load r7, [r8]
blt r6, r7, 1592
jmp 1671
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
add r8, r1, 8
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 8
store [r8], r6
jmp 1586
add r8, r1, 2
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
add r8, r1, 1  # PC 1679  fn fill_grid(buf, den, tmp, x, y, d, width, bits, factor)  frame 16
store [r8], r3
mov r6, 0
add r8, r1, 11
store [r8], r6
add r8, r1, 11
load r6, [r8]
add r8, r1, 7
load r7, [r8]
blt r6, r7, 1690
jmp 1788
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
add r8, r1, 11
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 11
store [r8], r6
jmp 1684
add r8, r1, 2
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
add r8, r1, 1  # PC 1796  fn measure(ctx, x, y)  frame 30
store [r8], r3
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
add r8, r1, 2
load r6, [r8]
mov r7, 14
add r6, r6, r7
add r8, r1, 13
store [r8], r6
add r8, r1, 2
load r6, [r8]
mov r7, 19
add r6, r6, r7
add r8, r1, 14
store [r8], r6
add r8, r1, 2
load r6, [r8]
mov r7, 24
add r6, r6, r7
add r8, r1, 15
store [r8], r6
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
add r8, r1, 1  # PC 2110  fn check(ctx, x, y, multiplier)  frame 12
store [r8], r3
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
add r8, r1, 2
load r6, [r8]
mov r7, 19
add r6, r6, r7
add r8, r1, 7
store [r8], r6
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
add r8, r1, 1  # PC 2207  fn normalize(ctx, x, y)  frame 10
store [r8], r3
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
add r8, r1, 1  # PC 2278  fn nonnegative(width, value)  frame 6
store [r8], r3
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
mov r4, 1
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
mov r4, 0
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
add r8, r1, 1  # PC 2322  fn signed_shift(width, value, count)  frame 12
store [r8], r3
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
add r8, r1, 1  # PC 2399  fn sample_at(iter, draw, i, width, u, axis, delta)  frame 22
store [r8], r3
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
add r8, r1, 4
load r6, [r8]
add r8, r1, 7
load r7, [r8]
beq r6, r7, 2508
jmp 2515
add r8, r1, 14
load r6, [r8]
add r8, r1, 8
load r7, [r8]
add r6, r6, r7
add r8, r1, 14
store [r8], r6
add r8, r1, 14
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
add r8, r1, 1  # PC 2523  fn objective_word(den, tmp, divisor, x, y, i, width, u, level, v, scale)  frame 26
store [r8], r3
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
add r8, r1, 1  # PC 2746  fn objective_reply(width, u, value, squares)  frame 18
store [r8], r3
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
add r8, r1, 1  # PC 2865  fn evaluate_at(ctx, x, y, level, draw, axis, delta)  frame 33
store [r8], r3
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
add r8, r1, 2
load r6, [r8]
mov r7, 14
add r6, r6, r7
add r8, r1, 15
store [r8], r6
add r8, r1, 2
load r6, [r8]
mov r7, 19
add r6, r6, r7
add r8, r1, 16
store [r8], r6
add r8, r1, 2
load r6, [r8]
mov r7, 24
add r6, r6, r7
add r8, r1, 17
store [r8], r6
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
add r8, r1, 2
load r6, [r8]
add r8, r1, 9
load r7, [r8]
sub r6, r6, r7
add r8, r1, 20
store [r8], r6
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
mov r6, 0
add r8, r1, 25
store [r8], r6
mov r6, 0
add r8, r1, 26
store [r8], r6
add r8, r1, 26
load r6, [r8]
add r8, r1, 9
load r7, [r8]
blt r6, r7, 3005
jmp 3126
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
add r8, r1, 26
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 26
store [r8], r6
jmp 2999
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
add r8, r1, 1  # PC 3170  fn attempt(ctx, x, y, level, draw)  frame 25
store [r8], r3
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
mov r6, 1
add r8, r1, 14
store [r8], r6
mov r6, 0
add r8, r1, 15
store [r8], r6
add r8, r1, 15
load r6, [r8]
add r8, r1, 7
load r7, [r8]
blt r6, r7, 3254
jmp 3399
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
add r8, r1, 16
load r6, [r8]
add r8, r1, 13
load r7, [r8]
sub r6, r6, r7
add r8, r1, 19
store [r8], r6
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
add r8, r1, 15
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 15
store [r8], r6
jmp 3248
add r8, r1, 14
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
add r8, r1, 1  # PC 3407  fn retry(ctx, x, y, level, draw)  frame 13
store [r8], r3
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
add r8, r1, 9
load r6, [r8]
mov r7, 0
bne r6, r7, 3442
jmp 3496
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
mov r4, 1
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
add r8, r1, 6
load r6, [r8]
add r8, r1, 7
load r7, [r8]
add r6, r6, r7
add r8, r1, 6
store [r8], r6
add r8, r1, 9
load r6, [r8]
mov r7, 1
sub r6, r6, r7
add r8, r1, 9
store [r8], r6
jmp 3437
mov r4, 0
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
add r8, r1, 1  # PC 3503  fn clamp(width, bound, value)  frame 10
store [r8], r3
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
add r8, r1, 3
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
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
add r8, r1, 4
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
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
add r8, r1, 1  # PC 3591  fn clear(ctx)  frame 12
store [r8], r3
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
mov r6, 0
add r8, r1, 9
store [r8], r6
add r8, r1, 9
load r6, [r8]
add r8, r1, 3
load r7, [r8]
blt r6, r7, 3639
jmp 3668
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
add r8, r1, 9
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 9
store [r8], r6
jmp 3633
mov r4, 0
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
add r8, r1, 1  # PC 3675  fn advance(ctx)  frame 30
store [r8], r3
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
mov r6, 0
add r8, r1, 18
store [r8], r6
add r8, r1, 18
load r6, [r8]
add r8, r1, 3
load r7, [r8]
blt r6, r7, 3786
jmp 3887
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
add r8, r1, 18
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 18
store [r8], r6
jmp 3780
mov r4, 0
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
add r8, r1, 1  # PC 3894  fn solve(ctx, x, y, level, tape, rounds, stride)  frame 12
store [r8], r3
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
add r8, r1, 7
load r6, [r8]
mov r7, 0
bne r6, r7, 3913
jmp 3979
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
mov r4, 0
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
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
add r8, r1, 6
load r6, [r8]
add r8, r1, 8
load r7, [r8]
add r6, r6, r7
add r8, r1, 6
store [r8], r6
add r8, r1, 7
load r6, [r8]
mov r7, 1
sub r6, r6, r7
add r8, r1, 7
store [r8], r6
jmp 3908
mov r4, 1
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
add r8, r1, 1  # PC 3986  fn mark(width, bins, square, value, threshold)  frame 20
store [r8], r3
add r8, r1, 5
load r6, [r8]
add r8, r1, 7
store [r8], r6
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
mov r6, 0
add r8, r1, 5
load r7, [r8]
sub r6, r6, r7
add r8, r1, 7
store [r8], r6
mov r6, 8
add r8, r1, 4
load r7, [r8]
mul r6, r6, r7
add r8, r1, 9
store [r8], r6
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
mov r4, 1
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
add r8, r1, 1  # PC 4120  fn marks(ctx, thresholds, use_acc)  frame 28
store [r8], r3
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
mov r6, 1
add r8, r1, 18
store [r8], r6
mov r6, 0
add r8, r1, 19
store [r8], r6
add r8, r1, 19
load r6, [r8]
add r8, r1, 5
load r7, [r8]
blt r6, r7, 4230
jmp 4317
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
add r8, r1, 19
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 19
store [r8], r6
jmp 4224
add r8, r1, 18
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
add r8, r1, 1  # PC 4325  fn paint(ctx, x, y, seed)  frame 34
store [r8], r3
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
add r8, r1, 15
load r6, [r8]
add r8, r1, 17
load r7, [r8]
mul r6, r6, r7
add r8, r1, 19
store [r8], r6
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
mov r6, 1
add r8, r1, 22
store [r8], r6
mov r6, 1
add r8, r1, 23
store [r8], r6
mov r6, 1
add r8, r1, 24
store [r8], r6
mov r6, 0
add r8, r1, 25
store [r8], r6
add r8, r1, 25
load r6, [r8]
add r8, r1, 11
load r7, [r8]
blt r6, r7, 4465
jmp 4596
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
add r8, r1, 24
load r6, [r8]
add r8, r1, 26
load r7, [r8]
mul r6, r6, r7
add r8, r1, 24
store [r8], r6
add r8, r1, 25
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 25
store [r8], r6
jmp 4459
add r8, r1, 24
load r6, [r8]
mov r7, 0
beq r6, r7, 4601
jmp 4605
add r8, r1, 23
load r6, [r8]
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
add r8, r1, 1  # PC 4629  fn classify(ctx, id, anchor, node, cut)  frame 15
store [r8], r3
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
add r8, r1, 7
load r6, [r8]
add r8, r1, 3
load r7, [r8]
mul r6, r6, r7
add r8, r1, 10
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r1, 4
load r7, [r8]
mul r6, r6, r7
add r8, r1, 11
store [r8], r6
add r8, r1, 6
load r6, [r8]
mov r7, 1
beq r6, r7, 4667
jmp 4705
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
add r8, r1, 1  # PC 4736  fn collect_ids(ctx, src, len, dst, anchor, node, cut, side)  frame 14
store [r8], r3
mov r6, 0
add r8, r1, 10
store [r8], r6
add r8, r1, 4
load r6, [r8]
mov r7, 0
bne r6, r7, 4746
jmp 4816
add r8, r1, 3
load r6, [r8]
load r6, [r6]
add r8, r1, 11
store [r8], r6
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
add r8, r1, 10
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 10
store [r8], r6
add r8, r1, 3
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 3
store [r8], r6
add r8, r1, 4
load r6, [r8]
mov r7, 1
sub r6, r6, r7
add r8, r1, 4
store [r8], r6
jmp 4741
add r8, r1, 10
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
add r8, r1, 1  # PC 4824  fn balanced(len, left, right)  frame 8
store [r8], r3
mov r6, 4095
add r8, r1, 2
load r7, [r8]
mul r6, r6, r7
add r8, r1, 5
store [r8], r6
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
mov r4, 3
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
mov r4, 0
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
add r8, r1, 1  # PC 4870  fn choose(ctx, src, len, dst, anchor, node)  frame 15
store [r8], r3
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
add r8, r1, 7
load r6, [r8]
add r8, r1, 8
load r7, [r8]
store [r6], r7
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
mov r4, 2
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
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
add r8, r1, 7
load r6, [r8]
add r8, r1, 8
load r7, [r8]
store [r6], r7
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
add r8, r1, 1  # PC 5071  fn copy_seed(dst, src, len)  frame 9
store [r8], r3
mov r6, 0
add r8, r1, 5
store [r8], r6
add r8, r1, 5
load r6, [r8]
add r8, r1, 4
load r7, [r8]
blt r6, r7, 5082
jmp 5113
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
add r8, r1, 5
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 5
store [r8], r6
jmp 5076
mov r4, 0
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
add r8, r1, 1  # PC 5120  fn draw(ctx, src, len, dst, node, cursor, range)  frame 20
store [r8], r3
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
add r8, r1, 9
load r6, [r8]
add r8, r1, 4
load r7, [r8]
blt r6, r7, 5140
jmp 5246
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
add r8, r1, 18
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
mov r4, 0
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
add r8, r1, 1  # PC 5253  fn sample_node(ctx, src, len, dst, node, cursor)  frame 19
store [r8], r3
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
add r8, r1, 13
load r6, [r8]
mov r7, 0
bne r6, r7, 5336
jmp 5399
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
add r8, r1, 18
load r6, [r8]
mov r7, 0
bne r6, r7, 5377
jmp 5385
add r8, r1, 18
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
add r8, r1, 7
load r6, [r8]
add r8, r1, 15
load r7, [r8]
add r6, r6, r7
add r8, r1, 7
store [r8], r6
add r8, r1, 13
load r6, [r8]
mov r7, 1
sub r6, r6, r7
add r8, r1, 13
store [r8], r6
jmp 5331
mov r4, 0
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
add r8, r1, 1  # PC 5406  fn enqueue(node, src, dst, len, cursor, next)  frame 12
store [r8], r3
add r8, r1, 2
load r6, [r8]
add r8, r1, 3
load r7, [r8]
store [r6], r7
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
add r8, r1, 2
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
add r8, r1, 1  # PC 5465  fn quota(len)  frame 5
store [r8], r3
add r8, r1, 2
load r6, [r8]
mov r7, 0
beq r6, r7, 5472
jmp 5479
mov r4, 1
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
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
add r8, r1, 1  # PC 5499  fn fork(ctx, node, src, dst, cursor, next, tag)  frame 32
store [r8], r3
add r8, r1, 3
load r6, [r8]
load r6, [r6]
add r8, r1, 9
store [r8], r6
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
mov r6, 3
add r8, r1, 14
load r7, [r8]
add r6, r6, r7
add r8, r1, 16
store [r8], r6
add r8, r1, 3
load r6, [r8]
add r8, r1, 16
load r7, [r8]
add r6, r6, r7
add r8, r1, 17
store [r8], r6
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
add r8, r1, 3
load r6, [r8]
add r8, r1, 8
load r7, [r8]
store [r6], r7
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
add r8, r1, 1  # PC 5722  fn process(ctx, node)  frame 17
store [r8], r3
add r8, r1, 3
load r6, [r8]
load r6, [r6]
add r8, r1, 4
store [r8], r6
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
add r8, r1, 7
load r6, [r8]
mov r7, 1
beq r6, r7, 5778
jmp 5806
add r8, r1, 3
load r6, [r8]
mov r7, 1
store [r6], r7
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
add r8, r1, 11
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
mov r6, 1
add r8, r1, 7
load r7, [r8]
blt r6, r7, 5811
jmp 5892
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
add r8, r1, 15
load r6, [r8]
mov r7, 0
bne r6, r7, 5848
jmp 5892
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
add r8, r1, 3
load r6, [r8]
mov r7, 0
store [r6], r7
add r8, r1, 11
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
add r8, r1, 1  # PC 5904  fn grow(ctx, head)  frame 4
store [r8], r3
add r8, r1, 3
load r6, [r8]
mov r7, 0
bne r6, r7, 5911
jmp 5928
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
mov r4, 0
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
add r8, r1, 1  # PC 5935  fn init_ids(dst, n)  frame 6
store [r8], r3
mov r6, 0
add r8, r1, 4
store [r8], r6
add r8, r1, 4
load r6, [r8]
add r8, r1, 3
load r7, [r8]
blt r6, r7, 5946
jmp 5965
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
add r8, r1, 4
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 4
store [r8], r6
jmp 5940
mov r4, 0
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
add r8, r1, 1  # PC 5972  fn build_tree(ctx, ids, i)  frame 28
store [r8], r3
add r8, r1, 2
load r6, [r8]
load r6, [r6]
add r8, r1, 5
store [r8], r6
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
add r8, r1, 1  # PC 6166  fn build(ctx)  frame 9
store [r8], r3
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
mov r6, 0
add r8, r1, 7
store [r8], r6
add r8, r1, 7
load r6, [r8]
add r8, r1, 5
load r7, [r8]
blt r6, r7, 6199
jmp 6226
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
add r8, r1, 7
load r6, [r8]
mov r7, 1
add r6, r6, r7
add r8, r1, 7
store [r8], r6
jmp 6193
add r8, r1, 3
load r4, [r8]
add r8, r1, 1
load r3, [r8]
load r9, [r1]
mov r0, r1
mov r1, r9
jmpr r3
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
sub r10, r0, 14
load r11, [r10]
mul r11, 18, r11
add r11, r4, r11
add r8, r10, 1
load r8, [r8]
mul r8, 4, r8
add r11, r11, r8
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
mov r0, r4
halt  # PC 6339  Success. Result in r0
