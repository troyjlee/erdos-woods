import Three.Orders.Expansion

/-!
# Changing the second coordinate modulo a monic polynomial

Expand in the shifted coordinate. Reduce the coefficients modulo the
d-th power before multiplying by the second Witt coordinate.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
noncomputable section
namespace ErdosWoods.Three.Orders
open Polynomial
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K] {p b h i : ℕ} {f : K[X]} {P Q : K[X][Y]}

open Finset
namespace Expansion

variable {g a L c : K[X]} {d : ℕ}

theorem affine_one (inv : g^d ∣ 1-a*L) :
    C (g^d) ∣ (Y+C (a*c)) - C a*(C L*Y+C c) := by
  obtain ⟨u,e⟩ := inv
  refine ⟨C u * Y,?_⟩
  have z := congrArg C e
  rw [map_sub,map_one,map_mul,map_mul] at z
  rw [map_mul]
  linear_combination Y * z

theorem affine_term (inv : g^d ∣ 1-a*L) (c z : K[X]) (i : ℕ) :
    C (g^d) ∣ C z * (Y+C (a*c))^i -
      C ((z*a^i) %ₘ (g^d)) * (C L*Y+C c)^i := by
  let B := C L*Y+C c
  have u := dvd_mul_of_dvd_right ((affine_one (c:=c) inv).trans
    (sub_dvd_pow_sub_pow _ _ i)) (C z)
  have v : C (g^d) ∣ C (z*a^i) - C ((z*a^i) %ₘ (g^d)) := by
    rw [← map_sub,modByMonic_eq_sub_mul_div,sub_sub_cancel,map_mul]
    exact dvd_mul_right _ _
  have sum := dvd_add u (dvd_mul_of_dvd_left v (B^i))
  unfold B at sum
  rw [mul_pow (C a) (C L*Y+C c),map_mul (C : K[X] →+* K[X][Y]) z,map_pow (C : K[X] →+* K[X][Y]) a i,
    mul_sub,← mul_assoc (C z),sub_mul,sub_add_sub_cancel] at sum
  exact sum

theorem affine_sum (inv : g^d ∣ 1-a*L) (c : K[X]) (R : K[X][Y]) :
    C (g^d) ∣ R.comp (Y+C (a*c)) -
      ∑ i ∈ range (R.natDegree+1),
        C ((R.coeff i*a^i) %ₘ (g^d)) * (C L*Y+C c)^i := by
  have e : R.comp (Y+C (a*c)) =
      ∑ i ∈ range (R.natDegree+1), C (R.coeff i) * (Y+C (a*c))^i := by
    conv_lhs => rw [R.as_sum_range_C_mul_X_pow]
    rw [Polynomial.sum_comp]
    simp only [mul_comp,C_comp,pow_comp,X_comp]
  rw [e,← sum_sub_distrib]
  exact dvd_sum fun _ _ => affine_term inv c _ _

theorem of_affine (hg : g.Monic) (small : d ≤ b)
    (inv : g^d ∣ 1-a*L) (t : Bound p g.natDegree (C L*Y+C c))
    (mp : P ∈ jet g (-(a*c)) d) (degree : P.natDegree ≤ b)
    (bound : Bound p (b*g.natDegree) P) :
    Expansion p (b*g.natDegree) d (C g) (C L*Y+C c) P := by
  let R := P.comp (Y+C (-(a*c)))
  have e : R.comp (Y+C (a*c)) = P := by
    unfold R
    rw [comp_assoc,add_comp,X_comp,C_comp,map_neg,add_neg_cancel_right,comp_X]
  have u := affine_sum inv c R
  rw [e] at u
  refine assemble hg t small bound ?_ ?_ ?_ u
  · intro i hi
    have le : i ≤ R.natDegree := Nat.le_of_lt_succ (mem_range.mp hi)
    unfold R at le
    rw [natDegree_comp,natDegree_X_add_C,mul_one] at le
    exact le.trans degree
  · intro i _
    rw [← natDegree_pow]
    exact natDegree_le_iff_degree_le.mpr
      ((degree_modByMonic_lt _ (hg.pow d)).le.trans degree_le_natDegree)
  · intro i _
    have q : g^(d-i) ∣ R.coeff i := jet_iff.mp mp i
    rw [modByMonic_eq_sub_mul_div]
    exact dvd_sub (dvd_mul_of_dvd_left q _) (dvd_mul_of_dvd_left
      (pow_dvd_pow _ (Nat.sub_le _ _)) _)

end Expansion

namespace Cubic
variable [Fact p.Prime] [CharP K p]

/-- Equation (3) with the weighted bound on every multiplier. -/
theorem bounded (hp : 866 < p) {x : K} (hx : (form K).eval x ≠ 0) :
    ∃ A : K[X][Y], A.natDegree ≤ 866 ∧ Bound p (Count.limit p) A ∧ atX x A = 1 ∧
      Expansion p (2598*p) 500 (first K p) (second K p) A := by
  obtain ⟨a,inv,A,m,le,t,z⟩ := auxiliary hp hx
  refine ⟨A,le,t,z,?_⟩
  have n : 2598*p = 866*((form K)^p).natDegree := by
    rw [natDegree_pow,form_deg];omega
  rw [n]
  apply Expansion.of_affine (d:=500) (b:=866) (c:=carry K p) ((form_monic K).pow p) (by decide) inv _ m le
  · exact t.mono (by rw [← n];unfold Count.limit;omega)
  rw [natDegree_pow,form_deg]
  exact second_bound K p

end Cubic
#print axioms Cubic.bounded
end ErdosWoods.Three.Orders
