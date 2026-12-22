import SpectralVisible
import SpectralOppositeResidues

/-!
# Evaluate triangular readings in an arbitrary module of signals
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Polar
open Matrix Finset NumberField
open scoped Classical
variable {R D Z : Type} [Fintype R] [CommRing D] [AddCommGroup Z] [Module D Z]
  {M T C : Matrix R R D} {x y : R → Z} {i : R} {U : Submodule D Z}

def applyRows (M : Matrix R R D) (x : R → Z) (i : R) := ∑ j, M i j • x j

theorem rows_add (M T : Matrix R R D) (x : R → Z) :
    applyRows (M+T) x = applyRows M x + applyRows T x := by
  funext i
  simp [applyRows,add_smul,sum_add_distrib]

theorem rows_smul (d : D) (M : Matrix R R D) (x : R → Z) :
    applyRows (d • M) x = d • applyRows M x := by
  funext i
  simp [applyRows,Finset.smul_sum,mul_smul]

theorem rows_plus (M : Matrix R R D) (x y : R → Z) :
    applyRows M (x+y) = applyRows M x + applyRows M y := by
  funext i
  simp [applyRows,smul_add,sum_add_distrib]

theorem rows_mul (M T : Matrix R R D) (x : R → Z) :
    applyRows (M*T) x = applyRows M (applyRows T x) := by
  funext i
  simp only [applyRows,mul_apply,Finset.sum_smul,Finset.smul_sum,mul_smul]
  rw [sum_comm]

theorem rows_mem (h : ∀ k, M i k ≠ 0 → x k ∈ U) : applyRows M x i ∈ U := by
  refine U.sum_mem fun k _ => ?_
  by_cases hk : M i k = 0
  · simp [hk]
  exact U.smul_mem _ (h k hk)

theorem rows_all (h : ∀ k, x k ∈ U) (M : Matrix R R D) (i : R) :
    applyRows M x i ∈ U := rows_mem fun k _ => h k

theorem solve_row [DecidableEq R] (hx : applyRows M x i ∈ U)
    (h : ∀ k, k ≠ i → M i k ≠ 0 → x k ∈ U) : M i i • x i ∈ U := by
  have hs : ∑ k ∈ univ.erase i, M i k • x k ∈ U := by
    refine U.sum_mem fun k hk => ?_
    by_cases he : M i k = 0
    · simp [he]
    exact U.smul_mem _ (h k (mem_erase.mp hk).1 he)
  have hr := U.sub_mem hx hs
  rwa [applyRows,← add_sum_erase _ (fun k => M i k • x k) (mem_univ i),
    add_sub_cancel_right] at hr

#print axioms solve_row

end ErdosWoods.Comparison.Orders.Tree.Polar
