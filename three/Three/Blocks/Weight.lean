import Three.Blocks.Choice
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Size of the repeated part in a block decomposition of N³ − N

This is the estimate (2) of Hexagon 2612.05329v1. We only require
log N ≥ 100000 for this step.
-/

set_option autoImplicit false
set_option exponentiation.threshold 3000
noncomputable section
namespace ErdosWoods.Three.Blocks
open Finset Real

def cubic (N : ℕ) := (N-1)*N*(N+1)

variable {N : ℕ}

theorem cubic_eq (hn : 2 ≤ N) : cubic N + N = N^3 := by
  unfold cubic
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2+n-1 = 1+n by omega]
  ring

theorem cubic_pos (hn : 2 ≤ N) : 0 < cubic N := by
  unfold cubic
  exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)

theorem cubic_le (hn : 2 ≤ N) : cubic N ≤ N^3 := by
  rw [← cubic_eq hn]; omega

theorem cubic_log (hn : 2 ≤ N) : 3*log N - 1 ≤ log (cubic N) := by
  have d : N ≤ cubic N :=
    le_trans (Nat.le_mul_of_pos_left N (show 0 < N-1 by omega)) (Nat.le_mul_of_pos_right _ (by omega))
  have e : N^3 ≤ 2*cubic N := by rw [← cubic_eq hn]; omega
  have pos := cubic_pos hn
  have nz : 0 < N := by omega
  have a := log_le_log (by positivity : (0:ℝ) < (N:ℝ)^3)
    (by exact_mod_cast e : (N:ℝ)^3 ≤ 2*cubic N)
  rw [log_pow,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)] at a
  linarith only [a,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem divides (k : Row) (B : Slot → ℕ) : repeated k B ∣ primary k B :=
  ⟨_,split_product k B⟩

structure Data (N : ℕ) where
  row : Row
  B : Slot → ℕ
  pos : ∀ j, 0 < B j
  prod : primary row B = cubic N
  lower : 179963 * log N ≤ 100000 * log (repeated row B)

namespace Data

def U (a : Data N) := repeated a.row a.B

theorem dvd (a : Data N) : a.U ∣ cubic N := a.prod ▸ divides a.row a.B

theorem upper (a : Data N) (hn : 2 ≤ N) : log a.U ≤ 3 * log N := by
  have pos := Nat.pos_of_dvd_of_pos a.dvd (cubic_pos hn)
  have v := (Nat.le_of_dvd (cubic_pos hn) a.dvd).trans (cubic_le hn)
  simpa using log_le_log (by positivity : (0:ℝ) < a.U) (show (a.U:ℝ) ≤ (N:ℝ)^3 by exact_mod_cast v)

end Data

theorem select (hn : 2 ≤ N) (high : 100000 ≤ log N)
    (bad : (primes (cubic N))^2500 ≤ N^2501) : Nonempty (Data N) := by
  have pos := cubic_pos hn
  obtain ⟨k,B,hb,eq,pay⟩ := six_blocks pos
  refine ⟨k,B,hb,eq,?_⟩
  have up : 0 < repeated k B := Nat.pos_of_dvd_of_pos (divides k B) (by rwa [eq])
  have pp : 0 < primes (cubic N) := prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have h := log_le_log (by positivity : (0:ℝ) < (cubic N:ℝ)^9)
    (by exact_mod_cast pay : (cubic N:ℝ)^9 ≤ (primes (cubic N):ℝ)^9 * (repeated k B:ℝ)^10)
  have a := log_le_log (by positivity : (0:ℝ) < (primes (cubic N):ℝ)^2500)
    (by exact_mod_cast bad : (primes (cubic N):ℝ)^2500 ≤ (N:ℝ)^2501)
  rw [log_mul (by positivity) (by positivity)] at h
  simp only [log_pow,Nat.cast_ofNat] at h a
  linarith only [high,h,a,cubic_log hn]

#print axioms select
end ErdosWoods.Three.Blocks
