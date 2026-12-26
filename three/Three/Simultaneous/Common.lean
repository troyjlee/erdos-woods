import Three.Simultaneous.Body
import Three.Orders.Roots
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Combining the denominators in the expansion

Equality is verified in the fraction field. Each side is an explicit
sum of polynomials in the original ring.
-/

set_option autoImplicit false
set_option exponentiation.threshold 300000
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Three.Simultaneous
open Finset

variable {R : Type*} [CommRing R] {a b c d i j n k p : ℕ} {x y : R}

open Polynomial Orders ErdosWoods.Three.Witt
open scoped Polynomial.Bivariate
variable {K : Type*} [Field K] {P : K[X][Y]} {f : K →+* R}
variable [Fact p.Prime] {s y₀ : WittVector p R}

set_option maxRecDepth 4096

theorem payment (t A B F : R) (p i : ℕ) (le : i ≤ 5000) :
    (t^(478296*p)*F) * (t^(166*p)*A)^(5000-i) * (t^(166*p)*B)^i =
    t^(1308296*p) * (F*A^(5000-i)*B^i) := by
  rw [mul_pow,mul_pow,mul_mul_mul_comm (t^(478296*p)),mul_mul_mul_comm,
    mul_assoc (t^(478296*p)),← pow_add,Nat.sub_add_cancel le,← pow_mul,← pow_add]
  rw [show 478296*p+166*p*5000 = 1308296*p by omega]

variable {S : Type*} [CommRing S] [CharP S p] {z : WittVector p S}

theorem mapped_term (φ : R →+* S) (f : K →+* R)
    (e : WittVector.map φ y₀ = (WittVector.map φ s)^55 * z)
    (ok : Bound p (8541*p) P) (le : i ≤ 5000) :
    φ (body (478296*p) f s y₀ P * top₀ s y₀ ^ (5000-i) * top₁ s y₀ ^ i) =
    φ (lo s)^(1308296*p) * pair (φ.comp f) (lo z) (hi z)
      (P * Cubic.first K p ^ (5000-i) * Cubic.second K p ^ i) := by
  rw [map_mul,map_mul,map_pow,map_pow,body_map φ (rest_bill ok) e,
    top₀_map,top₁_map,e,quot_zero (φ.comp f),quot_one (φ.comp f),lo_map,payment _ _ _ _ _ _ le,
    map_mul (pair ..),map_mul (pair ..),map_pow (pair ..),map_pow (pair ..)]

theorem common [IsDomain R] [CharP R p] (f : K →+* R)
    (nz : lo s ≠ 0) (y : WittVector p R) (ok : CanClear p (480673*p) P)
    (rep : Expansion p (8541*p) 5000 (Cubic.first K p) (Cubic.second K p) P) :
    ∃ T : ℕ → K[X][Y], (∀ i, Bound p (8541*p) (T i)) ∧
      lo s^(827623*p) * body (480673*p) f s y P =
        ∑ i ∈ range (5000+1), body (478296*p) f s y (T i) *
          top₀ s y^(5000-i) * top₁ s y^i := by
  let φ := algebraMap R (FractionRing R)
  have inj : Function.Injective φ := IsFractionRing.injective R _
  have : CharP (FractionRing R) p := CharP.of_ringHom_of_ne_zero φ p (Fact.out : p.Prime).ne_zero
  have nonzero : lo (WittVector.map φ s) ≠ 0 := by
    rw [lo_map]
    exact fun h => nz (inj (h.trans (map_zero φ).symm))
  obtain ⟨z,e⟩ := ratio nonzero (WittVector.map φ y)
  obtain ⟨T,t,b⟩ := rep
  refine ⟨T,t,inj ?_⟩
  rw [map_mul,map_pow,body_map φ ok e,← mul_assoc,← pow_add,
    show 827623*p+480673*p = 1308296*p by omega,b,map_sum,map_sum,mul_sum]
  exact sum_congr rfl fun i hi =>
    (mapped_term φ f e (t i) (Nat.le_of_lt_succ (mem_range.mp hi))).symm

#print axioms common

theorem payment_fine (t A B F : R) (p i : ℕ) (le : i ≤ 250000) :
    (t^(23901640*p)*F) * (t^(166*p)*A)^(250000-i) * (t^(166*p)*B)^i =
    t^(65401640*p) * (F*A^(250000-i)*B^i) := by
  rw [mul_pow,mul_pow,mul_mul_mul_comm (t^(23901640*p)),mul_mul_mul_comm,
    mul_assoc (t^(23901640*p)),← pow_add,Nat.sub_add_cancel le,← pow_mul,← pow_add]
  rw [show 23901640*p+166*p*250000 = 65401640*p by omega]

theorem mapped_term_fine (φ : R →+* S) (f : K →+* R)
    (e : WittVector.map φ y₀ = (WittVector.map φ s)^55 * z)
    (ok : Bound p (426815*p) P) (le : i ≤ 250000) :
    φ (body (23901640*p) f s y₀ P * top₀ s y₀ ^ (250000-i) * top₁ s y₀ ^ i) =
    φ (lo s)^(65401640*p) * pair (φ.comp f) (lo z) (hi z)
      (P * Cubic.first K p ^ (250000-i) * Cubic.second K p ^ i) := by
  rw [map_mul,map_mul,map_pow,map_pow,body_map φ (rest_bill_fine ok) e,
    top₀_map,top₁_map,e,quot_zero (φ.comp f),quot_one (φ.comp f),lo_map,payment_fine _ _ _ _ _ _ le,
    map_mul (pair ..),map_mul (pair ..),map_pow (pair ..),map_pow (pair ..)]

theorem common_fine [IsDomain R] [CharP R p] (f : K →+* R)
    (nz : lo s ≠ 0) (y : WittVector p R) (ok : CanClear p (24031602*p) P)
    (rep : Expansion p (426815*p) 250000 (Cubic.first K p) (Cubic.second K p) P) :
    ∃ T : ℕ → K[X][Y], (∀ i, Bound p (426815*p) (T i)) ∧
      lo s^(41370038*p) * body (24031602*p) f s y P =
        ∑ i ∈ range (250000+1), body (23901640*p) f s y (T i) *
          top₀ s y^(250000-i) * top₁ s y^i := by
  let φ := algebraMap R (FractionRing R)
  have inj : Function.Injective φ := IsFractionRing.injective R _
  have : CharP (FractionRing R) p := CharP.of_ringHom_of_ne_zero φ p (Fact.out : p.Prime).ne_zero
  have nonzero : lo (WittVector.map φ s) ≠ 0 := by
    rw [lo_map]
    exact fun h => nz (inj (h.trans (map_zero φ).symm))
  obtain ⟨z,e⟩ := ratio nonzero (WittVector.map φ y)
  obtain ⟨T,t,b⟩ := rep
  refine ⟨T,t,inj ?_⟩
  rw [map_mul,map_pow,body_map φ ok e,← mul_assoc,← pow_add,
    show 41370038*p+24031602*p = 65401640*p by omega,b,map_sum,map_sum,mul_sum]
  exact sum_congr rfl fun i hi =>
    (mapped_term_fine φ f e (t i) (Nat.le_of_lt_succ (mem_range.mp hi))).symm

end ErdosWoods.Three.Simultaneous
