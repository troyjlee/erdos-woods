import Three.Orders.Carry

/-! # The length-two Witt polynomial associated with X³-X -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
noncomputable section
namespace ErdosWoods.Three.Orders
open Polynomial
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K] {p b h i : ℕ} {f : K[X]} {P Q : K[X][Y]}

namespace Cubic

def form (R : Type*) [CommRing R] : R[X] := X^3-X

theorem form_deg (R : Type*) [CommRing R] [Nontrivial R] : (form R).natDegree = 3 := by
  rw [form,natDegree_sub_eq_left_of_natDegree_lt,natDegree_X_pow]
  rw [natDegree_X,natDegree_X_pow]
  decide

theorem form_monic (R : Type*) [CommRing R] [Nontrivial R] : (form R).Monic := by
  apply (monic_X_pow 3).sub_of_left
  rw [degree_X,degree_X_pow]
  exact WithBot.coe_lt_coe.mpr (show 1 < 3 by decide)

theorem form_map (K : Type*) [CommRing K] : (form ℤ).map (Int.castRingHom K) = form K := by
  rw [form,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_pow,Polynomial.map_X,form]

theorem form_reg [CharP K p] (hp : 2 < p) : IsCoprime (form K) (derivative (form K)) := by
  have u : (2:K) ≠ 0 := by
    have le := (CharP.cast_eq_zero_iff K p 2).not.mpr (fun d =>
      hp.not_ge (Nat.le_of_dvd (by decide) d))
    exact_mod_cast le
  have e : -(9*X)*form K + (3*X^2-2)*derivative (form K) = C (2:K) := by
    rw [form,map_sub,derivative_X_pow,derivative_X]
    simp only [map_ofNat,Nat.reduceSub,Nat.cast_ofNat]
    ring
  refine ⟨C ((2:K)⁻¹) * -(9*X), C ((2:K)⁻¹) * (3*X^2-2), ?_⟩
  rw [mul_assoc,mul_assoc, ← mul_add,e,← map_mul,inv_mul_cancel₀ u,map_one]

variable [Fact p.Prime] [CharP K p]

def carry (K : Type*) [CommRing K] (p : ℕ) [Fact p.Prime] : K[X] := Carry.c K p (form ℤ)

def first (K : Type*) [CommRing K] (p : ℕ) : K[X][Y] := C ((form K)^p)

def second (K : Type*) [CommRing K] (p : ℕ) [Fact p.Prime] : K[X][Y] :=
  C ((derivative (form K))^p)*Y + C (carry K p)

theorem derivative_carry :
    derivative (carry K p) = X^(p-1)*(derivative (form K))^p -
      (form K)^(p-1)*derivative (form K) := by
  rw [carry,Carry.derivative_c,form_map]

theorem carry_degree (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] :
    (carry K p).natDegree ≤ p*3 := by
  simpa only [carry,form_deg] using Carry.degree_c K p (form ℤ)

/-- A single congruence for all three roots replaces the separate local shifts. -/
theorem compatible {s : K[X]} (hp : 2 < p)
    (shift : ((form K)^p)^500 ∣ (derivative (form K))^p*s + carry K p) :
    (form K)^p ∣ form K*(X^(p-1)+derivative s) := by
  have reg : IsCoprime ((form K)^p) ((derivative (form K))^p) :=
    (form_reg hp).pow_left.pow_right
  have u := frozen_dvd (i:=500) (p:=p) (f:=form K) shift
  rw [map_add,derivative_mul,frozen (p:=p),zero_mul,zero_add,derivative_carry] at u
  have d := dvd_trans (dvd_pow_self ((form K)^p) (by decide : 500 ≠ 0)) u
  apply reg.dvd_of_dvd_mul_left
  have z := dvd_add (dvd_mul_of_dvd_right d (form K))
    (dvd_mul_right ((form K)^p) (derivative (form K)))
  convert z using 1
  rw [show (form K)^p = form K*(form K)^(p-1) from
    by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ p)]]
  ring

/-- The sharp auxiliary row, with the inverse retained for coefficient extraction. -/
theorem auxiliary (hp : 866 < p) {x : K} (hx : (form K).eval x ≠ 0) :
    ∃ a : K[X], ((form K)^p)^500 ∣ (1 - a*(derivative (form K))^p) ∧
      ∃ A ∈ jet ((form K)^p) (-(a * carry K p)) 500,
        A.natDegree ≤ 866 ∧ Bound p (Count.limit p) A ∧ atX x A = 1 := by
  have reg : IsCoprime ((derivative (form K))^p) (((form K)^p)^500) :=
    (form_reg (p:=p) (by omega)).symm.pow_left.pow_right.pow_right
  obtain ⟨a,b,e⟩ := reg
  have div : ((form K)^p)^500 ∣ 1 - a*(derivative (form K))^p :=
    ⟨b,by linear_combination -e⟩
  refine ⟨a,div,Count.row hp (form_monic K) (form_deg K) hx (compatible (by omega) ?_)⟩
  rw [show (derivative (form K))^p * -(a*carry K p) + carry K p =
      (1 - a*(derivative (form K))^p) * carry K p by ring]
  exact dvd_mul_of_dvd_left div _

end Cubic
#print axioms Cubic.auxiliary
end ErdosWoods.Three.Orders
