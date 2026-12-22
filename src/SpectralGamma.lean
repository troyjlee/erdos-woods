import SpectralScalarInvariant

/-!
# The total log residuals over all embeddings
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount
open scoped Classical
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) (n : ℕ)
open ErdosWoods.Comparison.Orders.Symmetric (J rank)
open Filtration Filtration.Clip
open Filter
open scoped Topology
variable {L H N m K d Z C : ℕ} {f : ℕ → ℝ} {B : Finset ℕ}

variable {A t} {p : ℕ}
namespace Settings
variable (V : Settings A t m K d Z C)
namespace Presentation
variable {V r F n}
variable (P : V.Presentation r F (frequencyCost F) n p)

open Matrix
open ErdosWoods.Comparison.Orders.Symmetric (Tuning roundSize stretch sizeOfRow
  rowSq rowNorm size_pos size_sq round_le rho_mul rho_one)

open ErdosWoods.Comparison.Orders.Symmetric (normalizedRho normalized_perp pivotSq pivotSq_pos
  upperRows rho_det_one)
open ErdosWoods.Comparison.Orders.Metric (insertBlock insertBlock_map insertBlock_mul
  insertBlock_det insertBlock_one predictionMatrix mapped perp gs)
variable (U : Pairing (𝓞 E)) (σ : E →+* ℂ)

variable {b' : P.plan.In → ℝ} (Z₀ : P.Rigged b')
open ErdosWoods.Comparison.Orders.Metric (predecessors prior rowOrder stack weighted scales balance)

def gamma (a : P.Packets ⊕ P.ColumnsOf) := ∑ τ, P.errLog U τ Z₀ a

theorem gamma_main (h : U.det = 1) (i : Rows (2*m)) :
    |P.gamma U Z₀ (.inr (P.mainCol i)) + Module.finrank ℚ E * Z₀.H -
       Module.finrank ℚ E * archPivot r.z (asField U) (2*m) i| ≤ Module.finrank ℚ E := by
  have hn : (Module.finrank ℚ E:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Module.finrank_pos.ne')
  have he : ∑ _σ : E →+* ℂ, Z₀.H = Module.finrank ℚ E * Z₀.H := by
    rw [sum_const,card_univ,nsmul_eq_mul,Embeddings.card]
  rw [gamma,archPivot,mul_div_cancel₀ _ hn,←he,← sum_add_distrib,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hsum := sum_le_sum (s:=univ) (fun τ _ => P.main_cost U τ Z₀ h i)
  simpa only [sum_const,card_univ,Embeddings.card,nsmul_eq_mul,mul_one] using hsum

theorem gamma_scalar (l : P.plan.Out) :
    |P.gamma U Z₀ (.inr (P.scalarCol l)) + Module.finrank ℚ E * Z₀.H| ≤ Module.finrank ℚ E := by
  have he : ∑ _σ : E →+* ℂ, Z₀.H = Module.finrank ℚ E * Z₀.H := by
    rw [sum_const,card_univ,nsmul_eq_mul,Embeddings.card]
  rw [gamma,←he,← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hsum := sum_le_sum (s:=univ) (fun τ _ => P.scalar_cost U τ Z₀ l)
  simpa only [sum_const,card_univ,Embeddings.card,nsmul_eq_mul,mul_one] using hsum

theorem gamma_total (h : U.det = 1) :
    ∑ i, P.gamma U Z₀ (.inr (P.mainCol i)) =
      ∑ i, P.gamma 1 Z₀ (.inr (P.mainCol i)) := by
  unfold gamma
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun σ _ => P.main_invariant U σ Z₀ h

theorem gamma_fixed (h : U.det = 1) (l : P.plan.Out) :
    P.gamma U Z₀ (.inr (P.scalarCol l)) = P.gamma 1 Z₀ (.inr (P.scalarCol l)) :=
  sum_congr rfl fun σ _ => P.scalar_invariant U σ Z₀ h l

theorem gamma_difference (a : P.Packets) :
    P.gamma U Z₀ (.inl a) = P.gamma 1 Z₀ (.inl a) :=
  sum_congr rfl fun σ _ => P.difference_invariant U σ Z₀ a

#print axioms gamma_main

end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
