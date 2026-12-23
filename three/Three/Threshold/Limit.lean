import Three.Blocks.Compact
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Conditional height cutoff for matching prime supports

The hypothesis Estimate is the radical inequality of Theorem 1 in
Hexagon 2612.05329v1. Its use is explicit throughout. This file
proves Corollary 2 from it for an arbitrary logarithmic threshold.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2600
noncomputable section
namespace ErdosWoods.Three.Threshold
open Real Finset Compact

/-- In the paper's notation the larger centre is N, and f(N)=N³−N. -/
def Estimate (H : ℝ) : Prop :=
  ∀ N : ℕ, 2 ≤ N → H ≤ log N → N^2501 < (primes (cubic N))^2500

def cutoff : ℝ := (2:ℝ)^31403743

variable {x y : ℕ} {H : ℝ}

theorem divides (lt : x < y)
    (inc : ∀ i < 3, (y+i).primeFactors ⊆ (x+i).primeFactors) :
    primes (cubic (y+1)) ∣ y-x := by
  have sub : (cubic (y+1)).primeFactors ⊆ (y-x).primeFactors := by
    intro p m
    obtain ⟨hp,d,_⟩ := Nat.mem_primeFactors.mp m
    have hit : ∃ i < 3, p ∣ y+i := by
      rw [cubic,Nat.add_sub_cancel,hp.dvd_mul,hp.dvd_mul] at d
      rcases d with (a|a)|a
      · exact ⟨0,by decide,a⟩
      · exact ⟨1,by decide,a⟩
      · exact ⟨2,by decide,a⟩
    obtain ⟨i,hi,u⟩ := hit
    have v := Nat.dvd_of_mem_primeFactors (inc i hi
      (Nat.mem_primeFactors.mpr ⟨hp,u,by omega⟩))
    have w := Nat.dvd_sub u v
    rw [Nat.add_sub_add_right] at w
    exact Nat.mem_primeFactors.mpr ⟨hp,w,by omega⟩
  exact dvd_trans (prod_dvd_prod_of_subset _ _ id sub) (Nat.prod_primeFactors_dvd _)

theorem small_radical (lt : x < y)
    (inc : ∀ i < 3, (y+i).primeFactors ⊆ (x+i).primeFactors) :
    (primes (cubic (y+1)))^2500 ≤ (y+1)^2501 := by
  have t := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (divides lt inc)
  exact (Nat.pow_le_pow_left (by omega : primes (cubic (y+1)) ≤ y+1) 2500).trans
    (Nat.pow_le_pow_right (by omega) (by decide))

theorem one_sided (bound : Estimate H) (lt : x < y)
    (inc : ∀ i < 3, (y+i).primeFactors ⊆ (x+i).primeFactors) : log (y+1:ℕ) < H := by
  by_contra! high
  exact (small_radical lt inc).not_gt (bound (y+1) (by omega) high)

/-- A consequence for the larger centre with the natural exponential displayed. -/
theorem counterexample (bound : Estimate cutoff) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) :
    log (y+1:ℕ) < (2:ℝ)^31403743 ∧ ((y+1:ℕ):ℝ) < exp ((2:ℝ)^31403743) := by
  have h := one_sided bound lt (fun i hi => (same i hi).symm.subset)
  refine ⟨h,?_⟩
  have u := exp_lt_exp.mpr h
  rwa [exp_log (by positivity)] at u

def cap (r : ℕ) : ℕ := 2^(2^(r+1))

theorem binary (n r : ℕ) (h : log n < (2:ℝ)^r) :
    n < cap r := by
  unfold cap
  by_contra! le
  have g := log_le_log (show (0:ℝ) < ((2^(2^(r+1)):ℕ):ℝ) by positivity)
    (Nat.cast_le (α:=ℝ) |>.mpr le)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_pow,Nat.cast_ofNat,pow_succ] at g
  have t := mul_le_mul_of_nonneg_left (by linarith only [log_two_gt_d9] : (1:ℝ) ≤ 2*log 2)
    (show 0 ≤ (2:ℝ)^r by positivity)
  rw [mul_one,← mul_assoc] at t
  exact h.not_ge (t.trans g)

/-- A convenient all-natural search bound, strictly below 2^(2^31403744). -/
theorem natural (bound : Estimate cutoff) (lt : x < y)
    (inc : ∀ i < 3, (y+i).primeFactors ⊆ (x+i).primeFactors) :
    y+1 < cap 31403743 :=
  binary (y+1) 31403743 (one_sided bound lt inc)

#print axioms divides
#print axioms counterexample
#print axioms natural
end ErdosWoods.Three.Threshold
