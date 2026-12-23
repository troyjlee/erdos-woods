import Three.Orders.Reduced

/-!
# Counting with the weights of the cleared polynomial

The first and second coordinate have denominators of degrees 55 and
56p. Raising the Y-weight to ⌈56p/55⌉ keeps differentiation inside the
same two-step filtration and reduces the degree needed in the chart.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ErdosWoods.Three.Orders
open Polynomial Finset
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K] {p : ℕ} {x : K}

namespace Count.Scaled

def weight (p : ℕ) := (56*p+54)/55

def limit (p : ℕ) := 375750*p/859 + 429*weight p + 858

def widths (p : ℕ) (i : Fin 859) := limit p + 1 - weight p * i.val

theorem widths_eq (p : ℕ) (i : Fin 859) :
    widths p i + weight p * i.val = limit p + 1 := by
  have t := Nat.mul_le_mul_left (weight p) (show i.val ≤ 858 by omega)
  unfold widths limit
  unfold weight at *
  exact Nat.sub_add_cancel (by omega)

theorem space (p : ℕ) :
    (∑ j, conditions (p*3) 500 j) + 858*(858+1) < ∑ i, widths p i := by
  have e : (∑ i, widths p i) + weight p * (859*(859-1)/2) = 859 * (limit p + 1) := by
    rw [← indices, mul_sum, ← sum_add_distrib,sum_const_nat (fun i _ => widths_eq p i),
      card_univ,Fintype.card_fin]
  have j : (∑ i : Fin 500, (500-i.val)) = 125250 := by
    have u : (∑ i : Fin 500, (500-i.val)) + (∑ i : Fin 500, i.val) = 500*500 := by
      rw [← sum_add_distrib,sum_const_nat (m:=500)
        (fun i _ => Nat.sub_add_cancel (Nat.le_of_lt i.isLt)),card_univ,Fintype.card_fin]
    rw [indices] at u
    exact Nat.add_right_cancel (u.trans (show 500*500 = 125250 + 500*(500-1)/2 by decide))
  unfold conditions
  rw [← sum_mul,j]
  unfold limit at e
  omega

theorem row [CharP K p] {f s : K[X]} (hp : 858 < p)
    (hf : f.Monic) (deg : f.natDegree = 3) (hx : f.eval x ≠ 0)
    (ok : f^p ∣ f*(X^(p-1)+derivative s)) :
    ∃ A ∈ jet (f^p) s 500, A.natDegree ≤ 858 ∧ Bound (weight p) (limit p) A ∧
      atX x A = 1 := by
  have dim : (∑ j, conditions (f^p).natDegree 500 j) + 858*(858+1) < ∑ i, widths p i := by
    rw [natDegree_pow,deg]
    exact space p
  have pq : p ≤ weight p := by unfold weight;omega
  obtain ⟨A,m,b,e⟩ := normalized (b:=858) pq (jet_stable hx ok) (by omega) hf.ne_zero deg.le hp
    (by decide) (hf.pow p) (w:=widths p) (fun i => (widths_eq p i).le) dim
  rw [Rank.limited_iff] at m
  exact ⟨A,m.1,m.2,b,e⟩

end Count.Scaled

namespace Cubic
variable [Fact p.Prime] [CharP K p]

set_option maxRecDepth 4096 in
/-- The new row has the same normalization, order and membership conditions. -/
theorem scaled (hp : 858 < p) (hx : (form K).eval x ≠ 0) :
    ∃ A : K[X][Y], Bound (Count.Scaled.weight p) (Count.Scaled.limit p) A ∧
      atX x A = 1 ∧ Expansion p (861*p) 500 (first K p) (second K p) A := by
  have reg : IsCoprime ((derivative (form K))^p) (((form K)^p)^500) :=
    (form_reg (p:=p) (by omega)).symm.pow_left.pow_right.pow_right
  obtain ⟨a,b,e⟩ := reg
  have div : ((form K)^p)^500 ∣ 1 - a*(derivative (form K))^p :=
    ⟨b,by linear_combination -e⟩
  have shift : (form K)^p ∣ form K*(X^(p-1)+derivative (-(a*carry K p))) := by
    apply compatible (by omega)
    rw [show (derivative (form K))^p * -(a*carry K p) + carry K p =
        (1 - a*(derivative (form K))^p) * carry K p by ring]
    exact dvd_mul_of_dvd_left div _
  obtain ⟨A,m,deg,small,unit⟩ := Count.Scaled.row hp (form_monic K) (form_deg K) hx shift
  refine ⟨A,small,unit,?_⟩
  have u : Bound p (Count.Scaled.limit p) A := by
    intro i hi
    have t := small i hi
    have q : p ≤ Count.Scaled.weight p := by unfold Count.Scaled.weight;omega
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right i q) _).trans t
  have bound : Bound p (858*((form K)^p).natDegree) A :=
    u.mono (by rw [natDegree_pow,form_deg];unfold Count.Scaled.limit Count.Scaled.weight;omega)
  have ex : Expansion p (858*((form K)^p).natDegree) 500 (first K p) (second K p) A := by
    refine Expansion.of_affine (d:=500) (b:=858) (c:=carry K p)
      (a:=a) (L:=(derivative (form K))^p) ((form_monic K).pow p) (by decide) ?_ ?_ m deg bound
    · exact div
    rw [natDegree_pow,form_deg]
    exact second_bound K p
  exact reduce_auxiliary (by omega) deg
    (u.mono (by unfold Count.Scaled.limit Count.Scaled.weight;omega)) ex

end Cubic

#print axioms Cubic.scaled
end ErdosWoods.Three.Orders
