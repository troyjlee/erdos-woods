import Mathlib.Data.Int.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Checking two finite sets of negative remainders

For a positive odd remainder u followed by −k, the signs give an upper bound
on u*k and the recurrence gives k+u ≡ 0 mod 8. The product identity supplies
a quick divisibility test. For surviving pairs we recover A and trace the
recurrence backwards to check whether the resulting height can be 8X².
-/

set_option autoImplicit false
set_option maxHeartbeats 300000000
set_option maxRecDepth 10000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Table

private def block (p : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => p (start+j) && block p start j

private def chunks (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | j+1 => block p (256*j) 256 && chunks p j

private def below (p : ℕ → Bool) (N : ℕ) : Bool :=
  chunks p (N/256) && block p (256*(N/256)) (N%256)

private def pairs (p : ℕ → ℕ → Bool) (L N : ℕ) : Bool :=
  below (fun i =>
    let u := 2*i+1
    below (fun j => p u (8*(j+1)-u%8)) ((L/u+u%8)/8)) N

def back (A c d : ℤ) : Bool :=
  let b := ((A+8)*c-512-d)/16
  let s := ((A+8)*b+128-c)/16
  let h := (A+8)*s-b-24
  decide (A<53) || h != (Int.sqrt (h/8))^2*8

def five (u k : ℤ) : Bool :=
  let A := (-k-4*u-1024)^2/(65536-u*k)
  let c := ((A+8)*u+2048+k)/16
  back A c u

def six (u k : ℤ) : Bool :=
  let A := (-k-4*u+4096)^2/(1048576-u*k)
  let d := ((A+8)*u-8192+k)/16
  let c := ((A+8)*d+2048-u)/16
  back A c d

def testFive (u k : ℕ) : Bool :=
  (u+128)^4 % (65536-u*k) != 0 || five u k

def testSix (u k : ℕ) : Bool :=
  ((u-512)+(512-u))^4 % (1048576-u*k) != 0 || six u k

private theorem fiveTable : pairs testFive 65535 32768 = true := by decide +kernel
private theorem sixTable : pairs testSix 1048575 1760 = true := by decide +kernel

private theorem block_at (p : ℕ → Bool) {a N i : ℕ} (h : block p a N = true)
    (hi : i<N) : p (a+i) = true := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [block,Bool.and_eq_true] at h
    by_cases e : i=N
    · rw [e];exact h.1
    exact ih h.2 (by omega)

private theorem chunks_at (p : ℕ → Bool) {N i : ℕ} (h : chunks p N = true)
    (hi : i<256*N) : p i = true := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [chunks,Bool.and_eq_true] at h
    by_cases e : i<256*N
    · exact ih h.2 e
    have f := block_at p h.1 (by omega : i-256*N<256)
    rwa [Nat.add_sub_of_le (by omega : 256*N≤i)] at f

private theorem below_at {p : ℕ → Bool} {N i : ℕ} (h : below p N = true)
    (hi : i<N) : p i = true := by
  rw [below,Bool.and_eq_true] at h
  by_cases e : i<256*(N/256)
  · exact chunks_at p h.1 e
  have f := block_at p h.2 (by omega : i-256*(N/256)<N%256)
  rwa [Nat.add_sub_of_le (by omega : 256*(N/256)≤i)] at f

private theorem pair_at {p : ℕ → ℕ → Bool} {L N u k : ℕ} (h : pairs p L N = true)
    (odd : u%2=1) (res : (k+u)%8=0) (prod : u*k≤L) (bound : u<2*N) :
    p u k = true := by
  have up : 0<u := by omega
  have kl : k ≤ L/u := (Nat.le_div_iff_mul_le up).mpr (by rw [mul_comm];exact prod)
  have b := below_at h (by omega : u/2<N)
  dsimp only at b
  rw [show 2*(u/2)+1=u by omega] at b
  have t := below_at b (by omega : k/8<(L/u+u%8)/8)
  rwa [show 8*(k/8+1)-u%8=k by omega] at t

theorem fifth {u k : ℕ} (odd : u%2=1) (res : (k+u)%8=0) (kp : 0<k)
    (prod : u*k≤65535) : testFive u k = true :=
  pair_at fiveTable odd res prod (by have := Nat.le_mul_of_pos_right u kp;omega)

theorem sixth {u k : ℕ} (odd : u%2=1) (res : (k+u)%8=0) (le : u<3520)
    (prod : u*k≤1048575) : testSix u k = true :=
  pair_at sixTable odd res prod le

#print axioms fifth
#print axioms sixth
end ErdosWoods.Three.Benelux.Dividing.Nine.Table
