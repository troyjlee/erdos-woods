import SpectralPolar

/-!
# Bound the presentation matrix against the actual column norm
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

variable (σ : E →+* ℂ)

theorem primary_product (i : P.plan.In) (l : Rows (2*m)) :
    ∑ k, (P.embedded σ i k / (sizeOfRow k:ℂ)) * primary r (2*m) σ k l =
      σ (P.mainMatrix i l) := by
  have h : P.embedded σ * (rho (2*m) (Selected.Q r.z)).map σ = P.mainMatrix.map σ := by
    rw [embedded,Matrix.mul_assoc,rho_cancel,Matrix.mul_one]
  have hi := congrArg (fun M => M i l) h
  simp only [Matrix.mul_apply,Matrix.map_apply] at hi
  refine Eq.trans (sum_congr rfl fun k _ => ?_) hi
  rw [primary,diagonal_mul,←mul_assoc,div_mul_cancel₀ _ (by exact_mod_cast (size_pos k).ne')]
  rfl

theorem polar_product (i : P.plan.In) (l : Rows (2*m) ⊕ P.plan.Out) :
    ∑ k, P.frameRow σ i k * P.polar σ k l =
      σ (P.matrix i ((Index.co P.plan.process.grade (2*m)).symm l)) := by
  cases l with
  | inl l =>
    simp only [polar,Fintype.sum_sum_type,frameRow,Sum.elim_inl,Sum.elim_inr,
      fromBlocks_apply₁₁,fromBlocks_apply₂₁,Matrix.zero_apply,mul_zero,sum_const_zero,add_zero]
    exact P.primary_product σ i l
  | inr l =>
    simp [polar,Fintype.sum_sum_type,frameRow,Matrix.one_apply]
    rfl

def reordered (i : P.plan.In) (k : P.ColumnsOf) :=
  P.frameRow σ i (Index.co P.plan.process.grade (2*m) k)

theorem row_product (i : P.plan.In) :
    vecMul (P.reordered σ i) (P.target σ) = fun j => σ (P.matrix i j) := by
  let e := Index.co P.plan.process.grade (2*m)
  ext j
  have h := P.polar_product σ i (e j)
  rw [show (Index.co P.plan.process.grade (2*m)).symm (e j) = j from e.symm_apply_apply j] at h
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans h

theorem target_frame (z : P.ColumnsOf → ℂ) :
    ∑ i, ‖∑ k, σ (P.matrix i k) * z k‖^2 ≤
      (operatorBound E s n K m)^2 * ∑ k, ‖∑ j, P.target σ k j * z j‖^2 := by
  let e := Index.co P.plan.process.grade (2*m)
  let w := P.target σ *ᵥ z
  calc
    _ = ∑ i, ‖P.reordered σ i ⬝ᵥ w‖^2 := by
      apply sum_congr rfl
      intro i _
      rw [show w = P.target σ *ᵥ z from rfl,dotProduct_mulVec,P.row_product σ]
      rfl
    _ = ∑ i, ‖∑ k, P.frameRow σ i k * w (e.symm k)‖^2 := by
      refine sum_congr rfl fun i _ => ?_
      congr 2
      exact Fintype.sum_equiv e _ _ (fun k => by rw [e.symm_apply_apply];rfl)
    _ ≤ _ := by
      refine le_trans (P.frame_dual σ (fun k => w (e.symm k))) (le_of_eq ?_)
      congr 1
      exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

#print axioms target_frame
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
