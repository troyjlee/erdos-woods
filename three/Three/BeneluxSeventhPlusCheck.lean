import Three.BeneluxSeventhCheck

/-! # Two short tests for the larger complementary factor at exponent 27

Write |z| = polynomial(A) + 2 (2162688 − d). Below 65537 we enumerate
A and the possible d, and above that point the short list of products
d(A+13) and divisors d. The test checks whether the remainder
divides eight times the fourteenth power of the parameter.
-/

set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 6000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Seventh.Plus
open Sixth

def check27 (A d : ℕ) : Bool :=
  8*(A:ℤ)^14 % ((A:ℤ)^14+16*(A:ℤ)^13-(Seventh.polynomial A+2*(2162688-(d:ℤ)))^2) != 0

def row (i : ℕ) : Bool :=
  let A := 129+8*i
  let lo := 28039944/(A+13)
  let hi := 28189944/(A+13)
  block (check27 A) lo (hi+1-lo)

def test (c d : ℕ) : Bool :=
  let A := c/d-13
  c%d != 0 || A%8 != 1 || check27 A d

def second (c : ℕ) : Bool := block (test c) 1 430

private theorem row_0 : block row 0 512 = true := by decide +kernel
private theorem row_1 : block row 512 512 = true := by decide +kernel
private theorem row_2 : block row 1024 512 = true := by decide +kernel
private theorem row_3 : block row 1536 512 = true := by decide +kernel
private theorem row_4 : block row 2048 512 = true := by decide +kernel
private theorem row_5 : block row 2560 512 = true := by decide +kernel
private theorem row_6 : block row 3072 512 = true := by decide +kernel
private theorem row_7 : block row 3584 512 = true := by decide +kernel
private theorem row_8 : block row 4096 512 = true := by decide +kernel
private theorem row_9 : block row 4608 512 = true := by decide +kernel
private theorem row_10 : block row 5120 512 = true := by decide +kernel
private theorem row_11 : block row 5632 512 = true := by decide +kernel
private theorem row_12 : block row 6144 512 = true := by decide +kernel
private theorem row_13 : block row 6656 512 = true := by decide +kernel
private theorem row_14 : block row 7168 512 = true := by decide +kernel
private theorem row_15 : block row 7680 496 = true := by decide +kernel

theorem row_at {i : ℕ} (l : 0≤i) (h : i<8176) : row i = true := by
  by_cases q0 : i<512
  · exact block_at (by omega) q0 row_0
  by_cases q1 : i<1024
  · exact block_at (by omega) q1 row_1
  by_cases q2 : i<1536
  · exact block_at (by omega) q2 row_2
  by_cases q3 : i<2048
  · exact block_at (by omega) q3 row_3
  by_cases q4 : i<2560
  · exact block_at (by omega) q4 row_4
  by_cases q5 : i<3072
  · exact block_at (by omega) q5 row_5
  by_cases q6 : i<3584
  · exact block_at (by omega) q6 row_6
  by_cases q7 : i<4096
  · exact block_at (by omega) q7 row_7
  by_cases q8 : i<4608
  · exact block_at (by omega) q8 row_8
  by_cases q9 : i<5120
  · exact block_at (by omega) q9 row_9
  by_cases q10 : i<5632
  · exact block_at (by omega) q10 row_10
  by_cases q11 : i<6144
  · exact block_at (by omega) q11 row_11
  by_cases q12 : i<6656
  · exact block_at (by omega) q12 row_12
  by_cases q13 : i<7168
  · exact block_at (by omega) q13 row_13
  by_cases q14 : i<7680
  · exact block_at (by omega) q14 row_14
  exact block_at (by omega) (by omega) row_15

private theorem second_0 : block second 28114234 256 = true := by decide +kernel
private theorem second_1 : block second 28114490 256 = true := by decide +kernel
private theorem second_2 : block second 28114746 256 = true := by decide +kernel
private theorem second_3 : block second 28115002 256 = true := by decide +kernel
private theorem second_4 : block second 28115258 256 = true := by decide +kernel
private theorem second_5 : block second 28115514 141 = true := by decide +kernel

theorem second_at {i : ℕ} (l : 28114234≤i) (h : i<28115655) : second i = true := by
  by_cases q0 : i<28114490
  · exact block_at (by omega) q0 second_0
  by_cases q1 : i<28114746
  · exact block_at (by omega) q1 second_1
  by_cases q2 : i<28115002
  · exact block_at (by omega) q2 second_2
  by_cases q3 : i<28115258
  · exact block_at (by omega) q3 second_3
  by_cases q4 : i<28115514
  · exact block_at (by omega) q4 second_4
  exact block_at (by omega) (by omega) second_5

#print axioms row_at
#print axioms second_at
end ErdosWoods.Three.Benelux.Dividing.Nine.Seventh.Plus
