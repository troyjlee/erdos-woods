import SpectralBlockPivot
import SpectralEntry
import SelectedPivotLog

/-!
# The projected predictor lengths of normalized symmetric rows
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Symmetric
open Finset NumberField Real Matrix
open ErdosWoods.Comparison.Orders.Metric
open scoped Classical ComplexConjugate InnerProductSpace
variable (n : ℕ) (A : Pairing ℂ)

def upperRows (i : Rows n) := univ.filter (i < ·)

def normalizedRho := rho n A * Matrix.diagonal (fun i : Rows n => (sizeOfRow i : ℂ)⁻¹)

def normalizeRow : (Rows n → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Rows n) where
  toFun x := WithLp.toLp 2 (fun i => x i * (sizeOfRow i : ℂ)⁻¹)
  map_add' x y := by ext; simp [add_mul]
  map_smul' a x := by ext; simp [mul_assoc]

theorem normalize_norm (x : Rows n → ℂ) :
    ‖normalizeRow n x‖ = rowNorm x := by
  rw [rowNorm_scaled,PiLp.norm_eq_of_L2]
  rfl

theorem normalize_vec (k : Rows n) :
    normalizeRow n (rho n A k) = vec (normalizedRho n A) k := by
  ext i
  change rho n A k i * (sizeOfRow i : ℂ)⁻¹ = normalizedRho n A k i
  rw [normalizedRho,Matrix.mul_diagonal]

theorem previous_normalized (i : Rows n) :
    previous (normalizedRho n A) (upperRows n) i = (rowTail n A i).map (normalizeRow n) := by
  rw [rowTail,Submodule.map_span]
  erw [Set.image_image]
  have h : (upperRows n i : Set (Rows n)) = Set.Ioi i := by ext; simp [upperRows]
  rw [previous,h]
  congr 2
  funext k
  exact (normalize_vec n A k).symm

theorem normalized_perp (hd : A.det ≠ 0) (i : Rows n) :
    ‖perp (normalizedRho n A) (upperRows n) i‖ = √(pivotSq n A i) := by
  have h := pivot_norm_min n A hd i
  apply le_antisymm
  · obtain ⟨x,hx,he⟩ := h.1
    rw [← he,← normalize_norm]
    apply perp_min
    rw [previous_normalized,← normalize_vec,←map_sub]
    exact Submodule.mem_map_of_mem (show rho n A i - x ∈ rowTail n A i by
      simpa using (rowTail n A i).neg_mem hx)
  have hm := projection (normalizedRho n A) (upperRows n) i
  rw [previous_normalized] at hm
  obtain ⟨x,hx,he⟩ := hm
  have hp : normalizeRow n (rho n A i - x) =
      perp (normalizedRho n A) (upperRows n) i := by
    rw [map_sub,normalize_vec,he,sub_sub_cancel]
  rw [← hp,normalize_norm]
  exact h.2 ⟨_,by simpa using (rowTail n A i).neg_mem hx,rfl⟩

#print axioms normalized_perp

end ErdosWoods.Comparison.Orders.Symmetric
