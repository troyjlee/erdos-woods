import SpectralHitGraph
import SpectralSheet

/-!
# Nonsingular leading stencils and the input permutation at each board cell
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

omit [NumberField E] in
theorem symmetric_nonsingular (B : Pairing (𝓞 E)) (hb : B.det ≠ 0) (l : ℕ) :
    (rho l B).det ≠ 0 := by
  let θ := algebraMap (𝓞 E) E
  have h : IsUnit (θ.mapMatrix B).det := by
    rw [← RingHom.map_det]
    exact isUnit_iff_ne_zero.mpr (RingOfIntegers.coe_ne_zero_iff.mpr hb)
  intro hz
  have hd := congrArg Matrix.det (Symmetric.rho_inv l (mul_nonsing_inv (B.map θ) h))
  rw [Matrix.det_mul,←rho_map,det_one] at hd
  have he : (θ.mapMatrix (rho l B)).det = 0 := by rw [← RingHom.map_det,hz,map_zero]
  exact (left_ne_zero_of_mul_eq_one hd) he

theorem rho_stencils (x : Board E F) (i : Index P.plan.process.grade) :
    (rho (Index.degree P.plan.process.grade (2*m) i) (P.stencils x i)).det ≠ 0 := by
  apply symmetric_nonsingular
  change Option P.plan.Out at i
  cases i with
  | none =>
    exact (r.sheet F (V.trace F) (2*m) (u:=1) zero_le_one).ne x.1⁻¹
      (r.cellLabel F x.1 x.2)
  | some l => exact (Matrix.det_one (n:=Fin 2) (R:=𝓞 E)) ▸ one_ne_zero

def assign (x : Board E F) : P.plan.In ≃ P.ColumnsOf :=
  (P.plan.process.supply.T x).e.trans P.permutation.symm

theorem assign_order (x : Board E F) (k : P.ColumnsOf) :
    P.plan.input x ((P.assign x).symm k) = P.vector x k := by
  let M := P.plan.process.supply.T x
  change P.plan.input x (M.e.symm (P.permutation k)) = _
  have h := M.order (M.e.symm (P.permutation k))
  rw [M.e.apply_symm_apply] at h
  exact h.symm

#print axioms rho_stencils
#print axioms assign_order

end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
