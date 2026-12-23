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

def limit (p : ℕ) := 37507500*p/8539 + 4269*weight p + 8538

def widths (p : ℕ) (i : Fin 8539) := limit p + 1 - weight p * i.val

theorem widths_eq (p : ℕ) (i : Fin 8539) :
    widths p i + weight p * i.val = limit p + 1 := by
  have t := Nat.mul_le_mul_left (weight p) (show i.val ≤ 8538 by omega)
  unfold widths limit
  unfold weight at *
  exact Nat.sub_add_cancel (by omega)

theorem space (p : ℕ) :
    (∑ j, conditions (p*3) 5000 j) + 8538*(8538+1) < ∑ i, widths p i := by
  have e : (∑ i, widths p i) + weight p * (8539*(8539-1)/2) = 8539 * (limit p + 1) := by
    rw [← indices, mul_sum, ← sum_add_distrib,sum_const_nat (fun i _ => widths_eq p i),
      card_univ,Fintype.card_fin]
  have j : (∑ i : Fin 5000, (5000-i.val)) = 12502500 := by
    have u : (∑ i : Fin 5000, (5000-i.val)) + (∑ i : Fin 5000, i.val) = 5000*5000 := by
      rw [← sum_add_distrib,sum_const_nat (m:=5000)
        (fun i _ => Nat.sub_add_cancel (Nat.le_of_lt i.isLt)),card_univ,Fintype.card_fin]
    rw [indices] at u
    exact Nat.add_right_cancel (u.trans (show 5000*5000 = 12502500 + 5000*(5000-1)/2 by decide))
  unfold conditions
  rw [← sum_mul,j]
  unfold limit at e
  omega

theorem row [CharP K p] {f s : K[X]} (hp : 8538 < p)
    (hf : f.Monic) (deg : f.natDegree = 3) (hx : f.eval x ≠ 0)
    (ok : f^p ∣ f*(X^(p-1)+derivative s)) :
    ∃ A ∈ jet (f^p) s 5000, A.natDegree ≤ 8538 ∧ Bound (weight p) (limit p) A ∧
      atX x A = 1 := by
  have dim : (∑ j, conditions (f^p).natDegree 5000 j) + 8538*(8538+1) < ∑ i, widths p i := by
    rw [natDegree_pow,deg]
    exact space p
  have pq : p ≤ weight p := by unfold weight;omega
  obtain ⟨A,m,b,e⟩ := normalized (b:=8538) pq (jet_stable hx ok) (by omega) hf.ne_zero deg.le hp
    (by decide) (hf.pow p) (w:=widths p) (fun i => (widths_eq p i).le) dim
  rw [Rank.limited_iff] at m
  exact ⟨A,m.1,m.2,b,e⟩

end Count.Scaled

namespace Cubic
variable [Fact p.Prime] [CharP K p]

private theorem scaled_order {d : ℕ} (hd : d = 5000) (hp : 8538 < p) (hx : (form K).eval x ≠ 0) :
    ∃ A : K[X][Y], Bound (Count.Scaled.weight p) (Count.Scaled.limit p) A ∧
      atX x A = 1 ∧ Expansion p (8541*p) d (first K p) (second K p) A := by
  have reg : IsCoprime ((derivative (form K))^p) (((form K)^p)^d) :=
    (form_reg (p:=p) (by omega)).symm.pow_left.pow_right.pow_right
  obtain ⟨a,b,e⟩ := reg
  have div : ((form K)^p)^d ∣ 1 - a*(derivative (form K))^p :=
    ⟨b,by linear_combination -e⟩
  have shift : (form K)^p ∣ form K*(X^(p-1)+derivative (-(a*carry K p))) := by
    apply compatible (by omega)
    apply dvd_trans (pow_dvd_pow _ (by omega : 500 ≤ d))
    rw [show (derivative (form K))^p * -(a*carry K p) + carry K p =
        (1 - a*(derivative (form K))^p) * carry K p by ring]
    exact dvd_mul_of_dvd_left div _
  have row := Count.Scaled.row hp (form_monic K) (form_deg K) hx shift
  rw [← hd] at row
  obtain ⟨A,m,deg,small,unit⟩ := row
  refine ⟨A,small,unit,?_⟩
  have u : Bound p (Count.Scaled.limit p) A := by
    intro i hi
    have t := small i hi
    have q : p ≤ Count.Scaled.weight p := by unfold Count.Scaled.weight;omega
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right i q) _).trans t
  have bound : Bound p (8538*((form K)^p).natDegree) A :=
    u.mono (by rw [natDegree_pow,form_deg];unfold Count.Scaled.limit Count.Scaled.weight;omega)
  have ex : Expansion p (8538*((form K)^p).natDegree) d (first K p) (second K p) A := by
    refine Expansion.of_affine (d:=d) (b:=8538) (c:=carry K p)
      (a:=a) (L:=(derivative (form K))^p) ((form_monic K).pow p) (by omega) div ?_ m deg bound
    rw [natDegree_pow,form_deg]
    exact second_bound K p
  exact reduce_auxiliary (by omega) deg
    (u.mono (by rw [hd]; unfold Count.Scaled.limit Count.Scaled.weight;omega)) ex

/-- A normalized row with order 5000 and the sharper weighted degree. -/
theorem scaled (hp : 8538 < p) (hx : (form K).eval x ≠ 0) :
    ∃ A : K[X][Y], Bound (Count.Scaled.weight p) (Count.Scaled.limit p) A ∧
      atX x A = 1 ∧ Expansion p (8541*p) 5000 (first K p) (second K p) A :=
  scaled_order rfl hp hx

end Cubic

#print axioms Cubic.scaled
end ErdosWoods.Three.Orders
