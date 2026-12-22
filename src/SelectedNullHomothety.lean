import SelectedNullControlled
import SelectedNullMixture

/-!
# Exact quadratic scaling of finite costs on replicated columns
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith.Local (norm_p_lt_one)
open scoped Classical
open Descent Real
open ErdosWoods.Comparison.Orders.Symmetric (contact)
open Null (Mode)
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] {t : ℚ}

open OAI.NumberTheory.Transcendence.Arith
open Selected Discount
variable [IsGalois ℚ E] (r : Radicals t E)
open ErdosWoods.Comparison.Four.Spectral (Size)
open ErdosWoods.Comparison.Orders.Symmetric (cross interaction prior)
variable {s : Size} (A : Layout s) (w : Bool → A.Piece → ℕ)
variable {D H N : ℕ} {f : Mode → ℕ → ℝ}

open Filtration
variable (S : Finset ℕ) (Q : ∀ v : FinPlace E, Prism v.resPrime E)
    {cuts : FinPlace E → Finset ℝ}
    (Y : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v))


variable (z : Weight A E) (c : ℕ)

theorem scale_interaction (v : FinPlace E) (P : Prism v.resPrime E) (u : ℝ) :
    interaction P (enumerate v A (c • z) u) = (c:ℝ)^2 * interaction P (enumerate v A z u) := by
  have hp (i : Jets.Slot v.resPrime E) :
      prior P i (enumerate v A (c • z) u) = c * prior P i (enumerate v A z u) := by
    rw [prior_sum,prior_sum,enumerate_sum,enumerate_sum]
    simp only [Pi.smul_apply,smul_eq_mul,Nat.cast_mul,mul_assoc,← mul_sum]
  rw [interaction,interaction,cross,cross,enumerate_sum,enumerate_sum,← mul_div_assoc]
  congr 1
  simp only [Pi.smul_apply,smul_eq_mul,Nat.cast_mul,hp,mul_sum]
  apply sum_congr rfl; intro g _
  apply sum_congr rfl; intro I _
  exact sum_congr rfl fun i _ => by ring

theorem scale_finite :
    finitePair A S Q Y (c • z) = (c:ℝ)^2 * finitePair A S Q Y z := by
  unfold finitePair Haar.Division.estimate
  simp only [scale_interaction,mul_sum]
  apply sum_congr rfl; intro v _
  exact sum_congr rfl fun i _ => by ring

theorem scale_form :
    Cost.form (frequencyCost A) (Function.uncurry (c • z)) =
      (c:ℝ)^2 * Cost.form (frequencyCost A) (Function.uncurry z) := by
  simp only [Cost.form,Function.uncurry,Pi.smul_apply,smul_eq_mul,
    Nat.cast_mul,mul_neg,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem scale_energy :
    frequencyEnergy A S Q Y (c • z) = (c:ℝ)^2 * frequencyEnergy A S Q Y z := by
  have hb : boardSquare A (c • z) = (c:ℝ)^2 * boardSquare A z := by
    simp only [boardSquare,Layout.average,Pi.smul_apply,smul_eq_mul,Nat.cast_mul,
      mul_pow,mul_assoc,← mul_sum]
  have hl : boardLength A (c • z) = (c:ℝ) * boardLength A z := by
    simp only [boardLength,Layout.logarithmic,Pi.smul_apply,smul_eq_mul,Nat.cast_mul,
      mul_assoc,← mul_sum]
  have hm : boardMass A (c • z) = (c:ℝ) * boardMass A z := by
    simp only [boardMass,Layout.average,Pi.smul_apply,smul_eq_mul,Nat.cast_mul,
      mul_assoc,← mul_sum]
  simp only [frequencyEnergy,Profile.energy,frequencyProfile,Function.curry_uncurry,
    scale_form,hb,hm,hl,scale_finite]
  ring

#print axioms scale_energy
end ErdosWoods.Comparison.Orders.Radicals
