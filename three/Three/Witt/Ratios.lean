import Three.Witt.Identity
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-!
# Clearing the two Witt denominators

The first and second generators are both put over the common
denominator S₀^(130p). This equalizes the cost of all one million factors.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace ErdosWoods.Three.Witt
open Finset WittVector

variable {p : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

open Orders

def top (n : ℕ) (s y : WittVector p R) :=
  lo s^p * hi y - n * lo y^p * hi s

theorem top_map (f : R →+* S) (n : ℕ) (s y : WittVector p R) :
    f (top n s y) = top n (WittVector.map f s) (WittVector.map f y) := by
  simp only [top,map_sub,map_mul,map_pow,map_natCast,lo_map,hi_map]

theorem top_mul [CharP R p] (n : ℕ) (s z : WittVector p R) :
    top n s (s^n*z) = lo s^((n+1)*p) * hi z := by
  rw [top,hi_mul,hi_pow,map_mul,map_pow,mul_pow,← pow_mul,Nat.mul_comm n p,pow_mul,
    Nat.mul_comm (n+1) p,pow_mul]
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one,pow_succ (lo s ^ p) (n+1),pow_succ (lo s ^ p) n]
    ring

def norm (s y : WittVector p R) := y^3 - y*s^86

theorem norm_mul (s z : WittVector p R) : norm s (s^43*z) = s^129*(z^3-z) := by
  rw [norm,mul_pow,← pow_mul,show 43*3 = 129 by decide,mul_right_comm (s^43) z,
    ← pow_add,show 43+86 = 129 by decide,mul_sub]

theorem norm_map (f : R →+* S) (s y : WittVector p R) :
    WittVector.map f (norm s y) = norm (WittVector.map f s) (WittVector.map f y) := by
  simp only [norm,map_sub,map_mul,map_pow]

def top₀ (s y : WittVector p R) := lo s^p * lo (norm s y)^p

def top₁ (s y : WittVector p R) := top 129 s (norm s y)

variable {K : Type*} [Field K]

theorem quot_zero (f : K →+* R) (s z : WittVector p R) :
    top₀ s (s^43*z) = lo s^(130*p) * pair f (lo z) (hi z) (Cubic.first K p) := by
  rw [top₀,norm_mul,map_mul,map_pow,mul_pow,← pow_mul,first_coord,← mul_assoc,
    ← pow_add,show p + 129*p = 130*p by omega]

theorem quot_one [CharP R p] (f : K →+* R) (s z : WittVector p R) :
    top₁ s (s^43*z) = lo s^(130*p) * pair f (lo z) (hi z) (Cubic.second K p) := by
  rw [top₁,norm_mul,top_mul,second_coord]

theorem top₀_map (f : R →+* S) (s y : WittVector p R) :
    f (top₀ s y) = top₀ (WittVector.map f s) (WittVector.map f y) := by
  simp only [top₀,map_mul,map_pow,← norm_map,lo_map]

theorem top₁_map (f : R →+* S) (s y : WittVector p R) :
    f (top₁ s y) = top₁ (WittVector.map f s) (WittVector.map f y) := by
  rw [top₁,top_map,norm_map,top₁]

theorem ratio [CharP K p] {s : WittVector p K} (nonzero : lo s ≠ 0)
    (y : WittVector p K) :
    ∃ z : WittVector p K, y = s^43 * z := by
  rw [lo_eq] at nonzero
  change s^43 ∣ y
  exact ((isUnit_of_coeff_zero_ne_zero s nonzero).pow 43).dvd

#print axioms quot_zero
#print axioms quot_one
#print axioms ratio
end ErdosWoods.Three.Witt
