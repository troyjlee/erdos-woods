import SpectralTerminals
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Basic.Real.Basic

/-!
# Absolute row bounds for common coordinate maps

Use the absolute row sum at a fixed embedding. Composition costs
the product and independent families cost the maximum. In particular
placing many scalar supplies in parallel does not multiply their cost.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Matrix Finset Sum
open scoped Classical
variable {E ι κ ν μ : Type} [Field E] [Fintype ι] [Fintype κ] [Fintype ν] [Fintype μ]
  {w : AbsoluteValue E ℝ} {L : Matrix ι κ E} {d b : ℝ}

structure Controls (w : AbsoluteValue E ℝ) (L : Matrix ι κ E) (d : ℝ) : Prop where
  one : 1 ≤ d
  rows : ∀ i, (∑ j, w (L i j)) ≤ d

namespace Controls

omit [Fintype ι] in
theorem mono (h : Controls w L d) (le : d ≤ b) : Controls w L b :=
  ⟨h.one.trans le, fun i => (h.rows i).trans le⟩

omit [Fintype ι] in
theorem mul {M : Matrix κ ν E} (h : Controls w L d) (g : Controls w M b) :
    Controls w (L * M) (d * b) := by
  have hb := zero_le_one.trans g.one
  refine ⟨one_le_mul_of_one_le_of_one_le h.one g.one, fun i => ?_⟩
  calc
    _ ≤ ∑ k, ∑ j, w (L i j * M j k) := sum_le_sum fun _ _ => w.sum_le _ _
    _ = ∑ j, w (L i j) * ∑ k, w (M j k) := by
      rw [sum_comm]
      simp only [map_mul,mul_sum]
    _ ≤ ∑ j, w (L i j) * b := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (g.rows j) (w.nonneg _)
    _ ≤ d * b := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (h.rows i) hb

omit [Fintype ι] [Fintype ν] in
theorem rename (h : Controls w L d) (i : ν ≃ ι) (k : μ ≃ κ) :
    Controls w (L.submatrix i k) d :=
  ⟨h.one, fun a => (Equiv.sum_comp k (fun x => w (L (i a) x))).le.trans (h.rows (i a))⟩

omit [Fintype ι] [Fintype ν] in
theorem pair {N : Matrix ν μ E} (h : Controls w L d) (g : Controls w N b) :
    Controls w (fromBlocks L 0 0 N) (max d b) := by
  refine ⟨h.one.trans (le_max_left _ _), ?_⟩
  rintro (i|i)
  · simpa [Fintype.sum_sum_type] using (h.rows i).trans (le_max_left d b)
  · simpa [Fintype.sum_sum_type] using (g.rows i).trans (le_max_right d b)

theorem identity (w : AbsoluteValue E ℝ) (ι : Type) [Fintype ι] [DecidableEq ι] :
    Controls w (1 : Matrix ι ι E) 1 := by
  refine ⟨le_rfl, fun i => ?_⟩
  simp [Matrix.one_apply, apply_ite w]

omit [Fintype ι] in
theorem neg (h : Controls w L d) : Controls w (-L) d :=
  ⟨h.one, fun i => by simpa using h.rows i⟩

theorem lower (h : Controls w L d) :
    Controls w (fromBlocks (1 : Matrix κ κ E) 0 L (1 : Matrix ι ι E)) (d+1) := by
  have hd := zero_le_one.trans h.one
  refine ⟨le_add_of_nonneg_left hd,?_⟩
  rintro (i|i)
  · simpa [Fintype.sum_sum_type] using ((identity w κ).rows i).trans (le_add_of_nonneg_left hd)
  · simpa [Fintype.sum_sum_type] using add_le_add (h.rows i) ((identity w ι).rows i)

theorem upper (h : Controls w L d) :
    Controls w (fromBlocks (1 : Matrix ι ι E) L 0 (1 : Matrix κ κ E)) (d+1) := by
  have hd := zero_le_one.trans h.one
  refine ⟨le_add_of_nonneg_left hd,?_⟩
  rintro (i|i)
  · rw [add_comm d]
    simpa [Fintype.sum_sum_type] using add_le_add ((identity w ι).rows i) (h.rows i)
  · simpa [Fintype.sum_sum_type] using ((identity w κ).rows i).trans (le_add_of_nonneg_left hd)

#print axioms mul
end Controls
end ErdosWoods.Comparison.Orders.Filtration
