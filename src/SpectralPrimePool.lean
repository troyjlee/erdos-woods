import SpectralAuxiliaryPrimes

/-!
# All auxiliary primes for the candidate average within one logarithmic budget
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Auxiliary
open Finset Filter Real
open scoped Classical
variable {I : Type} [Fintype I]

structure Pool (I : Type) [Fintype I] (G : ℕ) where
  Q : (Fin (G^2) × I) ↪ Nat.Primes
  large : ∀ i, G < (Q i).val
  upper : ∀ i, log (Q i).val ≤ (G:ℝ)^3
  budget : log ((∏ i, (Q i).val:ℕ):ℝ) ≤ (G:ℝ)^6

theorem pool_exists (I : Type) [Fintype I] :
    ∀ᶠ G : ℕ in atTop, Nonempty (Pool I G) := by
  filter_upwards [eventually_ge_atTop (Fintype.card I+3)] with G hG
  have ht : (Fintype.card I:ℝ) + 3 ≤ G := by exact_mod_cast hG
  have hp : (1:ℝ) ≤ G := by exact_mod_cast (by omega : 1 ≤ G)
  have hh : (Fintype.card (Fin (G^2) × I):ℝ) =
      (G:ℝ)^2 * Fintype.card I := by simp
  have hu : max (G:ℝ) 0 + 2 + Fintype.card (Fin (G^2) × I) ≤ (G:ℝ)^3 := by
    rw [hh,max_eq_left (by positivity)]
    have ht' := mul_le_mul_of_nonneg_left ht (sq_nonneg (G:ℝ))
    nlinarith only [ht',hp,one_le_pow₀ hp (n:=2),
      mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α:=ℝ) G)]
  obtain ⟨Q,hQ⟩ := many_primes (I:=Fin (G^2) × I) G
  have he (i) := (hQ i).2.trans hu
  refine ⟨Q,fun i => by exact_mod_cast (hQ i).1,he,?_⟩
  rw [Nat.cast_prod,log_prod (fun i _ => Nat.cast_ne_zero.mpr (Q i).property.ne_zero)]
  refine (sum_le_sum fun i _ => he i).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,hh]
  have hb : (Fintype.card I:ℝ) ≤ G := by linarith
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb
    (sq_nonneg (G:ℝ))) (by positivity : 0 ≤ (G:ℝ)^3)).trans_eq (by ring)

#print axioms pool_exists

end ErdosWoods.Comparison.Orders.Auxiliary
