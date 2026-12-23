import Three.Simultaneous.Body
import Three.Orders.Roots
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Combining the denominators in the expansion

Equality is verified in the fraction field. Each side is an explicit
sum of polynomials in the original ring.
-/

set_option autoImplicit false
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

theorem payment (t A B F : R) (p i : ℕ) (le : i ≤ 500) :
    (t^(145488*p)*F) * (t^(166*p)*A)^(500-i) * (t^(166*p)*B)^i =
    t^(228488*p) * (F*A^(500-i)*B^i) := by
  rw [mul_pow,mul_pow,mul_mul_mul_comm (t^(145488*p)),mul_mul_mul_comm,
    mul_assoc (t^(145488*p)),← pow_add,Nat.sub_add_cancel le,← pow_mul,← pow_add]
  rw [show 145488*p+166*p*500 = 228488*p by omega]

variable {S : Type*} [CommRing S] [CharP S p] {z : WittVector p S}

theorem mapped_term (φ : R →+* S) (f : K →+* R)
    (e : WittVector.map φ y₀ = (WittVector.map φ s)^55 * z)
    (ok : Bound p (2598*p) P) (le : i ≤ 500) :
    φ (body (145488*p) f s y₀ P * top₀ s y₀ ^ (500-i) * top₁ s y₀ ^ i) =
    φ (lo s)^(228488*p) * pair (φ.comp f) (lo z) (hi z)
      (P * Cubic.first K p ^ (500-i) * Cubic.second K p ^ i) := by
  rw [map_mul,map_mul,map_pow,map_pow,body_map φ (rest_bill ok) e,
    top₀_map,top₁_map,e,quot_zero (φ.comp f),quot_one (φ.comp f),lo_map,payment _ _ _ _ _ _ le,
    map_mul (pair ..),map_mul (pair ..),map_pow (pair ..),map_pow (pair ..)]

theorem common [IsDomain R] [CharP R p] (f : K →+* R)
    (nz : lo s ≠ 0) (y : WittVector p R) (ok : CanClear p (48520*p) P)
    (rep : Expansion p (2598*p) 500 (Cubic.first K p) (Cubic.second K p) P) :
    ∃ T : ℕ → K[X][Y], (∀ i, Bound p (2598*p) (T i)) ∧
      lo s^(179968*p) * body (48520*p) f s y P =
        ∑ i ∈ range (500+1), body (145488*p) f s y (T i) *
          top₀ s y^(500-i) * top₁ s y^i := by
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
    show 179968*p+48520*p = 228488*p by omega,b,map_sum,map_sum,mul_sum]
  exact sum_congr rfl fun i hi =>
    (mapped_term φ f e (t i) (Nat.le_of_lt_succ (mem_range.mp hi))).symm

#print axioms common
end ErdosWoods.Three.Simultaneous
