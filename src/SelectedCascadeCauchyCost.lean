import SelectedCascadeTaper
/-! The coefficient bound for a packet with the quadratic generating term. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix

namespace Hermite
open MvPolynomial
variable {D R S : Type} [Fintype D] [CommRing R] [CommRing S]

open Jacobi

theorem packet_bound {M : ℝ} {n : ℕ} (h : Covers M n) (x : D → ℂ)
    {y : D → ℂ} {B : Matrix D D ℂ}
    (h1 : ∀ i, ‖y i * x i‖ ≤ M)
    (h2 : ‖x ⬝ᵥ B *ᵥ x‖ ≤ M) :
    ‖eval x (packet n recFac y B)‖ ≤ exp ((x ⬝ᵥ y).re + (x ⬝ᵥ B *ᵥ x).re +
      (Fintype.card D+1)) := by
  have hl i := eval_series h x (C (y i) * X i)
    (by simpa using h1 i)
  have hq := eval_series h x (quadratic B) (by simpa [eval_quadratic] using h2)
  simp only [eval_quadratic] at hq
  rw [packet,map_mul,norm_mul,map_prod,norm_prod]
  refine (mul_le_mul (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hl i))
    hq (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [←exp_sum,←exp_add]
  simp only [map_mul,eval_C,eval_X,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,
    ← Complex.re_sum,dotProduct_comm x y]
  unfold dotProduct
  congr 1
  ring

def Fits (m : D → ℝ) (b : ℝ) (y : D → ℂ) (Z : Matrix D D ℂ) (k : D → ℕ) (M : ℝ) :=
  ∀ x : D → ℂ, (∀ i, ‖x i‖ = radius (m i) b (k i)) →
    (∀ i, ‖y i * x i‖ ≤ M) ∧ ‖x ⬝ᵥ taper b Z *ᵥ x‖ ≤ M

theorem coeff_bound {b : ℝ} {m : D → ℝ} (hb : 0 < b) (hm : ∀ i, 0 < m i)
    {y : D → ℂ} {Z : Matrix D D ℂ} {H M : ℝ} {n : ℕ} {k : D → ℕ}
    (h : Covers M n) (hf : Fits m b y Z k M)
    (hh : ∀ u, test (center m y) (weight m Z) u ≤ H) :
    ‖(packet n recFac y (taper b Z)).coeff (order k)‖ *
      (∏ i, radius (m i) b (k i) ^ k i) ≤
    exp (b * H / 2 + (∑ i, (k i:ℝ)) / 2 + (Fintype.card D + 1)) := by
  apply cauchy _ (order k) (fun i => radius (m i) b (k i)) (fun i => sqrt_nonneg _)
  intro x hx
  exact (packet_bound h x (hf x hx).1 (hf x hx).2).trans
    (exp_le_exp.mpr (add_le_add_left (print_bound hb hm hx hh) _))

#print axioms coeff_bound
end Hermite
end ErdosWoods.Comparison.Orders.Cascade
