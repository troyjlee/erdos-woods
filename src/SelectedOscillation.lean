import SelectedEstimate

/-!
# Discounted oscillation on a clean panel

A Lipschitz bound at the local frequency survives passing to the
base frequency because each dilated argument carries its reciprocal
discount. The resulting estimate is independent of the prime.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Haar
open OAI.NumberTheory.Beal Finset Real
open ErdosWoods.Comparison.Four.Spectral
open scoped Classical


structure Variation (F : Slot → ℝ → ℝ) (G : ℝ → ℝ) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  first : ∀ x u v, |F x u - F x v| ≤ c * |u-v|
  second : ∀ u v, |G u - G v| ≤ c * |u-v|

variable {s : Size} {p : Nat.Primes} {extra : Finset ℝ} {I : Band}
  {F : Slot → ℝ → ℝ} {G : ℝ → ℝ} {u v c δ : ℝ}

theorem Clean.displaced (h : Clean (cuts s p extra) I) (hu : u ∈ I) (hv : v ∈ I)
    (hF : Variation F G c) {i : ℕ} (hi : i < 10) (b : Bool) :
    |readAt s p b i u F G / (p.val:ℝ)^i - readAt s p b i v F G / (p.val:ℝ)^i| ≤
      c * |u-v| := by
  have hp := pow_pos (show 0 < (p.val:ℝ) by exact_mod_cast p.prop.pos) i
  rw [← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have he : c * |u-v| * (p.val:ℝ)^i =
      c * |(p.val:ℝ)^i*u - (p.val:ℝ)^i*v| := by
    rw [← mul_sub,abs_mul,abs_of_pos hp]
    ring
  rw [he,readAt_active,readAt_active,h.active hu hv hi b,h.multiplicity hu hv hi b]
  cases Haar.active s p b i v with
  | none =>
    simp only [Option.elim_none,sub_self,abs_zero]
    exact mul_nonneg hF.nonneg (abs_nonneg _)
  | some x =>
    simp only [Option.elim_some]
    split
    · exact hF.first x _ _
    · exact hF.second _ _

theorem Clean.oscillation (h : Clean (cuts s p extra) I) (hu : u ∈ I) (hv : v ∈ I)
    (hF : Variation F G c) :
    |discounted s p F G u - discounted s p F G v| ≤ 20 * c * |u-v| := by
  rw [discounted,discounted,← sum_sub_distrib]
  calc
    _ ≤ ∑ _i ∈ range 10, ∑ _b : Bool, c * |u-v| := by
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
      rw [← sum_sub_distrib]
      exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun b _ =>
        h.displaced hu hv hF (mem_range.mp hi) b)
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem Division.Fine.discounted_error {R : Division (base p) (cuts s p extra)}
    (h : R.Fine δ) (hδ : 0 ≤ δ) (hF : Variation F G c) (hint : s.Integrable F G) :
    |R.estimate (discounted s p F G) - s.layers F G| ≤ 20 * c * δ := by
  have h₀ : 0 ≤ 20 * c := mul_nonneg (by norm_num) hF.nonneg
  refine (R.estimate_error (discounted_total s p F G hint) (δ := 20 * c * δ)
    (fun I hI u hu => ?_)).trans
    (mul_le_of_le_one_left (mul_nonneg h₀ hδ) (base_width_le_one p))
  exact ((R.clean I hI).oscillation (sample_mem I) hu hF).trans
    (mul_le_mul_of_nonneg_left (h I hI _ (sample_mem I) _ hu) h₀)

end ErdosWoods.Comparison.Orders.Haar
