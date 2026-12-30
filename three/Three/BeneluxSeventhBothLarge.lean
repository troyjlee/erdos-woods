import Three.BeneluxSeventhCheck

/-! # Offset sieve from 65537 at exponent 27

For each divisor h of u², the relation 172032 A = u + j h determines j
modulo 65536 since A ≡ 1 mod 8 and h is odd. The inequality A < 8h
leaves at most 21 values to test.
-/

set_option autoImplicit false
set_option maxHeartbeats 480000000
set_option maxRecDepth 9000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Seventh.Both
open Sixth

def start (u h : ℤ) : ℤ :=
  let r := 1-h^2
  (172032-u)*h*(1+r+r^2+r^3+r^4+r^5)%65536

def probe (u h j : ℤ) : Bool :=
  let t := u+j*h
  let A := t/172032
  t%172032 != 0 || decide (A<65537) || A^2%h != 0 ||
    8*A^14 % (A^14+16*A^13-(Seventh.polynomial A+2*u)^2) != 0

def group (u h : ℤ) : Bool :=
  let j := start u h
  block (fun i => probe u h (j+i*65536)) 0 21

def large (u : ℕ) : Bool :=
  (u%4 != 1 && u%4 != 2) ||
  Turn.fourth (fun h => h%2 != 1 || decide (h<8193) || group u h) u 2

private theorem large_0 : block large 2162125 64 = true := by decide +kernel
private theorem large_1 : block large 2162189 64 = true := by decide +kernel
private theorem large_2 : block large 2162253 64 = true := by decide +kernel
private theorem large_3 : block large 2162317 64 = true := by decide +kernel
private theorem large_4 : block large 2162381 64 = true := by decide +kernel
private theorem large_5 : block large 2162445 64 = true := by decide +kernel
private theorem large_6 : block large 2162509 64 = true := by decide +kernel
private theorem large_7 : block large 2162573 64 = true := by decide +kernel
private theorem large_8 : block large 2162637 64 = true := by decide +kernel
private theorem large_9 : block large 2162701 64 = true := by decide +kernel
private theorem large_10 : block large 2162765 56 = true := by decide +kernel

theorem large_at {i : ℕ} (l : 2162125≤i) (h : i<2162821) : large i = true := by
  by_cases q0 : i<2162189
  · exact block_at (by omega) q0 large_0
  by_cases q1 : i<2162253
  · exact block_at (by omega) q1 large_1
  by_cases q2 : i<2162317
  · exact block_at (by omega) q2 large_2
  by_cases q3 : i<2162381
  · exact block_at (by omega) q3 large_3
  by_cases q4 : i<2162445
  · exact block_at (by omega) q4 large_4
  by_cases q5 : i<2162509
  · exact block_at (by omega) q5 large_5
  by_cases q6 : i<2162573
  · exact block_at (by omega) q6 large_6
  by_cases q7 : i<2162637
  · exact block_at (by omega) q7 large_7
  by_cases q8 : i<2162701
  · exact block_at (by omega) q8 large_8
  by_cases q9 : i<2162765
  · exact block_at (by omega) q9 large_9
  exact block_at (by omega) (by omega) large_10

#print axioms large_at
end ErdosWoods.Three.Benelux.Dividing.Nine.Seventh.Both
