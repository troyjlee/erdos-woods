import SelectedCascadeCauchyCost
/-! The compensated finite Hermite bound. The loss is logarithmic in the largest degree. -/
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

open PowerPrice Jacobi

def overhead (D : Type) [Fintype D] (b : ℝ) : ℝ :=
  (Fintype.card D:ℝ) * (2+log b) + 1

theorem overhead_pos {b : ℝ} (hb : 1 ≤ b) : 0 < overhead D b := by
  have := log_nonneg hb
  unfold overhead
  positivity

theorem compensated {b : ℝ} {m : D → ℝ} (hb : 1 ≤ b) (hm : ∀ i, 0 < m i)
    {y : D → ℂ} {Z : Matrix D D ℂ} {H M : ℝ} {n : ℕ} {k : D → ℕ}
    {L : ℝ} (hL : 1 ≤ L) (hk : ∀ i, (k i:ℝ) ≤ L)
    (h : Covers M n) (hf : Fits m b y Z k M)
    (hh : ∀ u, test (center m y) (weight m Z) u ≤ H) :
    ‖entry n recFac y (taper b Z) k‖ * (∏ i, exp (-b * pen (m i) b (k i))) ≤
    exp (b * H / 2 + overhead D L) := by
  have hb' := zero_lt_one.trans_le hb
  have h0 := coeff_bound hb' hm h hf hh
  have h1 : ∏ i, ((k i).factorial : ℝ) * exp (-b * pen (m i) b (k i)) * exp (k i / 2:ℝ) ≤
      ∏ i, exp (1+log L) * radius (m i) b (k i) ^ k i :=
    prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => absorb (hm i) hb hL (hk i))
  rw [prod_mul_distrib,prod_mul_distrib,prod_mul_distrib,←exp_sum univ (fun i => (k i:ℝ)/2),←sum_div,prod_const,card_univ,
    ← exp_nat_mul] at h1

  rw [entry,norm_mul,norm_prod]
  simp only [Complex.norm_natCast]
  apply le_of_mul_le_mul_right _ (exp_pos ((∑ i, (k i:ℝ))/2))
  refine le_trans (b := ‖(packet n recFac y (taper b Z)).coeff (order k)‖ *
      (exp ((Fintype.card D : ℝ) * (1+log L)) *
        ∏ i, radius (m i) b (k i) ^ k i)) ?_ ?_
  · convert mul_le_mul_of_nonneg_left h1 (norm_nonneg _) using 1
    ring
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left h0 (by positivity)).trans_eq ?_
  rw [←exp_add,←exp_add,overhead]
  congr 1
  ring

#print axioms compensated
end Hermite
end ErdosWoods.Comparison.Orders.Cascade
