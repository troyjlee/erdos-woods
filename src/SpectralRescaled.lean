import SpectralRigged
import SpectralWidth

/-!
# Determinant of the realized presentation

After the unmarked rows have been adjoined the multiplier is divided by
the exact product of the packet rescalings. Squaring removes any signs
introduced by the reindexing of individual levels.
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
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E]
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
variable {c : Board E F → Board E F → ℝ}
  (P : V.Presentation r F c n p)

open Matrix
open ErdosWoods.Comparison.Orders.Symmetric (Tuning roundSize stretch sizeOfRow
  rowSq rowNorm size_pos size_sq round_le rho_mul rho_one)

variable {b : P.plan.In → ℝ} (R : P.Rigged b)

def adjuster (x : Board E F) : E := ∏ i, (R.scalar i:E) ^ P.plan.input x i

theorem adjuster_ne (x : Board E F) : P.adjuster R x ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (P.nonzero_scalar R i)

theorem volume_scaled (x : Board E F) (h : ∀ i, P.plan.input x i ≤ H) :
    Jet.multiple (P.augmented R x) H = (P.lifts x).volume H * (P.adjuster R x)⁻¹ :=
  (P.lifts x).enlarge_volume (Z:=P.overField R) (P.nonzero_scalar R) R.rows h

theorem volume_sq (x : Board E F) (h : ∀ i, P.plan.input x i ≤ H)
    (hm : ∀ i, (V.schedule r F).list m m x i ≤ H) :
    (Jet.multiple (P.augmented R x) H * P.adjuster R x)^2 = V.product r F x ^ 2 := by
  rw [P.volume_scaled R x h, mul_assoc,inv_mul_cancel₀ (P.adjuster_ne R x),mul_one]
  exact (r.actual s (2*m)).layers_sq _ _ _ _ hm

theorem volume_arch (x : Board E F) (h : ∀ i, P.plan.input x i ≤ H)
    (hm : ∀ i, (V.schedule r F).list m m x i ≤ H) :
    archScalar (Jet.multiple (P.augmented R x) H) =
      archScalar (V.product r F x) - ∑ i, (P.plan.input x i:ℝ) * archScalar (R.scalar i:E) := by
  have he := congrArg archScalar (P.volume_sq R x h hm)
  rw [archScalar_sq, archScalar_sq] at he
  rw [eq_sub_iff_add_eq,← mul_right_inj' (show (2:ℝ) ≠ 0 by norm_num),←he]
  congr 1
  unfold archScalar
  simp_rw [mul_sum]
  rw [sum_comm (γ:=P.plan.In),←sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  have wp {z : E} (hz : z ≠ 0) : w z ≠ 0 := ((Place.inf w).abv.pos hz).ne'
  rw [map_mul,log_mul (wp (Jet.multiple_ne (P.augmented R x) H)) (wp (P.adjuster_ne R x)),
    adjuster,map_prod,log_prod (fun i _ => wp (pow_ne_zero (P.plan.input x i) (P.nonzero_scalar R i))),mul_add,mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [map_pow,log_pow]
  ring

#print axioms volume_arch
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
