import SelectedCascadeBoard
/-! Eliminating the lower triangular matrix on the first positions. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open scoped Matrix.Norms.L2Operator
open Matrix
namespace Jacobi
variable {D : Type} [Fintype D]

namespace Trail
variable {N : ℕ}

theorem triangular_inv {M : Matrix D D ℝ} (w : D → ℝ)
    (diag : ∀ i, 0 < M i i) (t : ∀ i j, M i j ≠ 0 → i = j ∨ w j < w i) :
    ∀ i j, M⁻¹ i j ≠ 0 → i = j ∨ w j < w i := by
  have hd := mul_nonsing_inv M ((isUnit_iff_isUnit_det _).mp (triangular_unit w diag t))
  intro x j hx
  by_contra ha
  let s := univ.filter fun i => M⁻¹ i j ≠ 0 ∧ ¬ (i = j ∨ w j < w i)
  obtain ⟨i,hi,hle⟩ := exists_min_image s w ⟨x,mem_filter.mpr ⟨mem_univ _,hx,ha⟩⟩
  obtain ⟨hij,h⟩ := (mem_filter.mp hi).2
  have e := congrArg (fun Z => Z i j) hd
  have hh : i ≠ j := fun he => h (.inl he)
  simp only [mul_apply,one_apply_ne hh] at e
  rw [sum_eq_single i] at e
  · exact mul_ne_zero (diag i).ne' hij e
  · intro k _ hk
    by_cases hm : M i k = 0
    · rw [hm,zero_mul]
    have hki := (t i k hm).resolve_left (Ne.symm hk)
    by_cases hv : M⁻¹ k j = 0
    · rw [hv,mul_zero]
    exact (hki.not_ge (hle k (mem_filter.mpr ⟨mem_univ _,hv,by
      rintro (rfl|h')
      · exact h (.inr hki)
      exact h (.inr (h'.trans hki))⟩))).elim
  exact fun h => (h (mem_univ i)).elim

namespace Sheet
variable {B : Board D} (g : Sheet B N)

def first := g.L.submatrix root root
def origin (i : D) := (B.base i).lo

theorem low (i j : D) (h : g.first i j ≠ 0) :
    i = j ∨ (B.base j).lo < (B.base i).lo := by
  simpa [Board.freq,root] using (g.triangularL (root i) (root j) h)

theorem baseUnit : IsUnit g.first.det := (isUnit_iff_isUnit_det _).mp
  (triangular_unit (origin (B:=B)) (fun i => g.posL (root i)) g.low)

theorem backward :
    ∀ i j, g.first⁻¹ i j ≠ 0 → i = j ∨ (B.base j).lo < (B.base i).lo :=
  triangular_inv (origin (B:=B)) (fun i => g.posL (root i)) g.low

theorem compose : matC g.first * matC g.first⁻¹ = 1 := by
  rw [← map_mul,mul_nonsing_inv _ g.baseUnit,map_one]

end Sheet
#print axioms Sheet.backward
end Trail
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
