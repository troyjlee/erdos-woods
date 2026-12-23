import Three.Orders.Many
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic

/-!
# Integer carries for the second Witt coordinate

All divisions by p occur in the polynomial ring over the integers.
Only the resulting identities are transferred to characteristic p.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace ErdosWoods.Three.Orders
open Polynomial
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K] {p b h i : ℕ} {f : K[X]} {P Q : K[X][Y]}

namespace Carry

variable [Fact p.Prime]

theorem lift_pow (p : ℕ) [Fact p.Prime] (K : Type*) [CommRing K] [CharP K p] (g : ℤ[X]) :
    (g.comp (X^p)).map (Int.castRingHom K) = (g.map (Int.castRingHom K))^p := by
  rw [← frobenius_def (R:=K[X]) p]
  induction g using Polynomial.induction_on' with
  | add a b ha hb => rw [add_comp,Polynomial.map_add,Polynomial.map_add,map_add,ha,hb]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp]
    simp only [Polynomial.map_mul, Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
      Int.coe_castRingHom,map_intCast,map_mul,map_pow,frobenius_def]

theorem divisible (p : ℕ) [Fact p.Prime] (g : ℤ[X]) :
    C (p:ℤ) ∣ g.comp (X^p) - g^p := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  have z : (g.comp (X^p) - g^p).map (Int.castRingHom (ZMod p)) = 0 := by
    rw [Polynomial.map_sub,lift_pow,Polynomial.map_pow,sub_self]
  apply (CharP.intCast_eq_zero_iff (ZMod p) p _).mp
  change Int.castRingHom (ZMod p) _ = 0
  rw [← coeff_map,z,coeff_zero]

def quotient (p : ℕ) [Fact p.Prime] (g : ℤ[X]) := Classical.choose (divisible p g)

theorem quotient_eq (p : ℕ) [Fact p.Prime] (g : ℤ[X]) :
    g.comp (X^p) - g^p = C (p:ℤ)*quotient p g := Classical.choose_spec (divisible p g)

theorem reg (p : ℕ) [Fact p.Prime] : C (p:ℤ) ≠ 0 := by
  have hp := (Fact.out : p.Prime).ne_zero
  exact C_ne_zero.mpr (by exact_mod_cast hp)

theorem quotient_degree (p : ℕ) [Fact p.Prime] (g : ℤ[X]) :
    (quotient p g).natDegree ≤ p*g.natDegree := by
  have u := natDegree_sub_le (g.comp (X^p)) (g^p)
  rw [quotient_eq,natDegree_C_mul (C_ne_zero.mp (reg p)), natDegree_comp,natDegree_X_pow,
    natDegree_pow,mul_comm g.natDegree,max_self] at u
  exact u

theorem derivative_int (p : ℕ) [Fact p.Prime] (g : ℤ[X]) :
    derivative (quotient p g) = X^(p-1)*(derivative g).comp (X^p) -
      g^(p-1)*derivative g := by
  have u := congrArg derivative (quotient_eq p g)
  rw [map_sub,derivative_comp,derivative_X_pow,derivative_pow,derivative_mul,
    derivative_C,zero_mul,zero_add] at u
  apply mul_left_cancel₀ (reg p)
  rw [← u]
  ring

theorem product_int (p : ℕ) [Fact p.Prime] (g z : ℤ[X]) :
    quotient p (g*z) = quotient p g * z.comp (X^p) + g^p*quotient p z := by
  apply mul_left_cancel₀ (reg p)
  rw [← quotient_eq, mul_comp,mul_pow]
  linear_combination z.comp (X^p) * quotient_eq p g + g^p * quotient_eq p z

def c (K : Type*) [CommRing K] (p : ℕ) [Fact p.Prime] (g : ℤ[X]) : K[X] :=
  (quotient p g).map (Int.castRingHom K)

theorem degree_c (K : Type*) [CommRing K] (p : ℕ) [Fact p.Prime] (g : ℤ[X]) :
    (c K p g).natDegree ≤ p*g.natDegree :=
  natDegree_map_le.trans (quotient_degree p g)

variable [CharP K p]

theorem derivative_c (g : ℤ[X]) :
    derivative (c K p g) = X^(p-1)*(derivative (g.map (Int.castRingHom K)))^p -
      (g.map (Int.castRingHom K))^(p-1)*derivative (g.map (Int.castRingHom K)) := by
  unfold c
  rw [derivative_map,derivative_int,Polynomial.map_sub,Polynomial.map_mul,lift_pow,
    Polynomial.map_pow,Polynomial.map_X,Polynomial.map_mul,Polynomial.map_pow,derivative_map]

theorem product (g z : ℤ[X]) :
    c K p (g*z) = c K p g * (z.map (Int.castRingHom K))^p +
      (g.map (Int.castRingHom K))^p * c K p z := by
  unfold c
  rw [product_int,Polynomial.map_add,Polynomial.map_mul,lift_pow,Polynomial.map_mul,
    Polynomial.map_pow]

end Carry
#print axioms Carry.derivative_c
end ErdosWoods.Three.Orders
