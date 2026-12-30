import Three.BeneluxSeventhCheck

/-! # Offset sieve below 65537 at exponent 27

The divisor h of A² fixes the constant term modulo h. For each
candidate h with 8h ≥ A we enumerate just that progression.
-/

set_option autoImplicit false
set_option maxHeartbeats 480000000
set_option maxRecDepth 9000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Seventh.Both
open Sixth

def check27 (u A : ℕ) : Bool :=
  8*(A:ℤ)^14 % ((A:ℤ)^14+16*(A:ℤ)^13-(Seventh.polynomial A+2*u)^2) != 0

def shortList (A h : ℕ) : Bool :=
  let t := 172032*A+28114944/(A+13)
  decide (8*h<A) || block (fun i =>
    let u := 172032*A-i*h
    (u%4 != 1 && u%4 != 2) || check27 u A)
    ((t-2169400)/h) ((t-2156200)/h+1-(t-2169400)/h)

def small (i : ℕ) : Bool :=
  Turn.fourth (shortList (129+8*i)) (129+8*i) 2

private theorem small_0 : block small 0 512 = true := by decide +kernel
private theorem small_1 : block small 512 512 = true := by decide +kernel
private theorem small_2 : block small 1024 512 = true := by decide +kernel
private theorem small_3 : block small 1536 512 = true := by decide +kernel
private theorem small_4 : block small 2048 512 = true := by decide +kernel
private theorem small_5 : block small 2560 512 = true := by decide +kernel
private theorem small_6 : block small 3072 512 = true := by decide +kernel
private theorem small_7 : block small 3584 512 = true := by decide +kernel
private theorem small_8 : block small 4096 512 = true := by decide +kernel
private theorem small_9 : block small 4608 512 = true := by decide +kernel
private theorem small_10 : block small 5120 512 = true := by decide +kernel
private theorem small_11 : block small 5632 512 = true := by decide +kernel
private theorem small_12 : block small 6144 512 = true := by decide +kernel
private theorem small_13 : block small 6656 512 = true := by decide +kernel
private theorem small_14 : block small 7168 512 = true := by decide +kernel
private theorem small_15 : block small 7680 496 = true := by decide +kernel

theorem small_at {i : ℕ} (l : 0≤i) (h : i<8176) : small i = true := by
  by_cases q0 : i<512
  · exact block_at (by omega) q0 small_0
  by_cases q1 : i<1024
  · exact block_at (by omega) q1 small_1
  by_cases q2 : i<1536
  · exact block_at (by omega) q2 small_2
  by_cases q3 : i<2048
  · exact block_at (by omega) q3 small_3
  by_cases q4 : i<2560
  · exact block_at (by omega) q4 small_4
  by_cases q5 : i<3072
  · exact block_at (by omega) q5 small_5
  by_cases q6 : i<3584
  · exact block_at (by omega) q6 small_6
  by_cases q7 : i<4096
  · exact block_at (by omega) q7 small_7
  by_cases q8 : i<4608
  · exact block_at (by omega) q8 small_8
  by_cases q9 : i<5120
  · exact block_at (by omega) q9 small_9
  by_cases q10 : i<5632
  · exact block_at (by omega) q10 small_10
  by_cases q11 : i<6144
  · exact block_at (by omega) q11 small_11
  by_cases q12 : i<6656
  · exact block_at (by omega) q12 small_12
  by_cases q13 : i<7168
  · exact block_at (by omega) q13 small_13
  by_cases q14 : i<7680
  · exact block_at (by omega) q14 small_14
  exact block_at (by omega) (by omega) small_15

#print axioms small_at
end ErdosWoods.Three.Benelux.Dividing.Nine.Seventh.Both
