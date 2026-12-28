import Three.Orders.Reduced

/-!
# Counting with the weights of the cleared polynomial

The first and second coordinate have denominators of degrees 43 and
44p. Raising the Y-weight to ⌈44p/43⌉ keeps differentiation inside the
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

def weight (p : ℕ) := (44*p+42)/43

def limit (p : ℕ) := 1500001500000*p/1704973 + 852486*weight p + 1704972

def widths (p : ℕ) (i : Fin 1704973) := limit p + 1 - weight p * i.val

theorem widths_eq (p : ℕ) (i : Fin 1704973) :
    widths p i + weight p * i.val = limit p + 1 := by
  have t := Nat.mul_le_mul_left (weight p) (show i.val ≤ 1704972 by omega)
  unfold widths limit
  unfold weight at *
  exact Nat.sub_add_cancel (by omega)

/-- Keep the lengths symbolic when summing the two arithmetic progressions. -/
private theorem widths_sum {n : ℕ} (f : Fin n → ℕ) (w a : ℕ)
    (h : ∀ i, f i + w * i.val = a) :
    (∑ i, f i) + w * (n*(n-1)/2) = n * a := by
  rw [← indices, mul_sum, ← sum_add_distrib,sum_const_nat (fun i _ => h i),
    card_univ,Fintype.card_fin]

private theorem conditions_sum (d q : ℕ) :
    (∑ i, conditions q d i) = (d*d - d*(d-1)/2)*q := by
  have u : (∑ i : Fin d, (d-i.val)) + (∑ i : Fin d, i.val) = d*d := by
    rw [← sum_add_distrib,sum_const_nat (m:=d)
      (fun i _ => Nat.sub_add_cancel (Nat.le_of_lt i.isLt)),card_univ,Fintype.card_fin]
  rw [indices] at u
  unfold conditions
  rw [← sum_mul, show d*d - d*(d-1)/2 = ∑ i : Fin d, (d-i.val) by omega]

theorem space (p : ℕ) :
    (∑ j, conditions (p*3) 1000000 j) + 1704972*(1704972+1) < ∑ i, widths p i := by
  have e := widths_sum (widths p) (weight p) (limit p + 1) (widths_eq p)
  rw [conditions_sum]
  suffices ∀ z : ℕ, z + weight p * (1704973*(1704973-1)/2) = 1704973 * (limit p + 1) →
      500000500000 * (p*3) + 1704972*(1704972+1) < z from this _ e
  intro z hz
  unfold limit at hz
  omega

theorem row [CharP K p] {f s : K[X]} (hp : 1704972 < p)
    (hf : f.Monic) (deg : f.natDegree = 3) (hx : f.eval x ≠ 0)
    (ok : f^p ∣ f*(X^(p-1)+derivative s)) :
    ∃ A ∈ jet (f^p) s 1000000, A.natDegree ≤ 1704972 ∧ Bound (weight p) (limit p) A ∧
      atX x A = 1 := by
  have dim : (∑ j, conditions (f^p).natDegree 1000000 j) + 1704972*(1704972+1) < ∑ i, widths p i := by
    rw [natDegree_pow,deg]
    exact space p
  have pq : p ≤ weight p := by unfold weight;omega
  obtain ⟨A,m,b,e⟩ := normalized (b:=1704972) pq (jet_stable hx ok) (by omega) hf.ne_zero deg.le hp
    (by decide) (hf.pow p) (w:=widths p) (fun i => (widths_eq p i).le) dim
  rw [Rank.limited_iff] at m
  exact ⟨A,m.1,m.2,b,e⟩

end Count.Scaled

namespace Cubic
variable [Fact p.Prime] [CharP K p]

private theorem scaled_order {d : ℕ} (hd : d = 1000000) (hp : 1704972 < p) (hx : (form K).eval x ≠ 0) :
    ∃ A : K[X][Y], Bound (Count.Scaled.weight p) (Count.Scaled.limit p) A ∧
      atX x A = 1 ∧ Expansion p (1704975*p) d (first K p) (second K p) A := by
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
  have bound : Bound p (1704972*((form K)^p).natDegree) A :=
    u.mono (by rw [natDegree_pow,form_deg];unfold Count.Scaled.limit Count.Scaled.weight;omega)
  have ex : Expansion p (1704972*((form K)^p).natDegree) d (first K p) (second K p) A := by
    refine Expansion.of_affine (d:=d) (b:=1704972) (c:=carry K p)
      (a:=a) (L:=(derivative (form K))^p) ((form_monic K).pow p) (by omega) div ?_ m deg bound
    rw [natDegree_pow,form_deg]
    exact second_bound K p
  exact reduce_auxiliary (by omega) deg
    (u.mono (by rw [hd]; unfold Count.Scaled.limit Count.Scaled.weight;omega)) ex

/-- A normalized row with order 1000000 and the sharper weighted degree. -/
theorem scaled (hp : 1704972 < p) (hx : (form K).eval x ≠ 0) :
    ∃ A : K[X][Y], Bound (Count.Scaled.weight p) (Count.Scaled.limit p) A ∧
      atX x A = 1 ∧ Expansion p (1704975*p) 1000000 (first K p) (second K p) A :=
  scaled_order rfl hp hx

end Cubic

#print axioms Cubic.scaled
end ErdosWoods.Three.Orders
