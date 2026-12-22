import SpectralTilt

/-!
# Controlling the main block after common depth cancellation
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

theorem gamma_plain :
    (Module.finrank ℚ E:ℝ) * gram (2*m) - Symmetric.rank (2*m) * (Module.finrank ℚ E:ℝ) * (Z₀.H+1) ≤
      ∑ i, P.gamma 1 Z₀ (.inr (P.mainCol i)) := by
  have ha : asField (1 : Pairing (𝓞 E)) = (1 : Pairing E) :=
    Matrix.map_one (algebraMap (𝓞 E) E) (map_zero _) (map_one _)
  have h (i : Rows (2*m)) :
      (Module.finrank ℚ E:ℝ) * archPivot r.z 1 (2*m) i - (Module.finrank ℚ E:ℝ) * (Z₀.H+1) ≤
        P.gamma 1 Z₀ (.inr (P.mainCol i)) := by
    have he := (abs_le.mp (P.gamma_main 1 Z₀ Matrix.det_one i)).1
    rw [ha] at he
    linarith only [he]
  have ht := sum_le_sum (s:=univ) fun i _ => h i
  rw [sum_sub_distrib,←mul_sum,r.plain_pivot_sum,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_fin,←mul_assoc] at ht
  simpa only [Symmetric.rank,Nat.cast_add,Nat.cast_one] using ht

theorem tilted (v : FinPlace E) {a : ℝ} (ha : 0 ≤ a) (w : ℝ) :
    (∑ i, tilt (2*m) a i * (w +
      P.gamma (r.integralFrame v).direct Z₀ (.inr (P.mainCol i)))) ≤
      (Module.finrank ℚ E:ℝ) * J (2*m) * a * log 2 +
      Symmetric.rank (2*m) * ((2*m:ℕ):ℝ) * a * Module.finrank ℚ E := by
  let h := (r.integralFrame v).direct
  let d : ℝ := Module.finrank ℚ E
  have hU : asField h = (r.archFrame v).direct := by
    rw [←r.integralFrame_arch v,FlagBasis.map_direct]
    rfl
  have hh (i : Rows (2*m)) :
      tilt (2*m) a i * (w + P.gamma h Z₀ (.inr (P.mainCol i))) ≤
      d * (tilt (2*m) a i * archPivot r.z (r.archFrame v).direct (2*m) i) +
      tilt (2*m) a i * (w - d * Z₀.H) + ((2*m:ℕ):ℝ) * a * d := by
    have he := P.gamma_main h Z₀ (FlagBasis.det_direct _) i
    rw [hU] at he
    have hb := mul_le_mul (tilt_le (2*m) i ha) he (abs_nonneg _) (by positivity)
    rw [← abs_mul] at hb
    unfold d
    linarith only [(le_abs_self _).trans hb]
  have ht := sum_le_sum (s:=univ) fun i _ => hh i
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,r.frame_pivot_sum,
    ← sum_mul,tilt_zero,zero_mul,add_zero,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin] at ht
  simpa only [d,h,Symmetric.rank,Nat.cast_add,Nat.cast_one,mul_assoc] using ht

#print axioms tilted

end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
