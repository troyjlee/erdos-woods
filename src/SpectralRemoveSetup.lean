import SpectralSelectForward

/-!
# Remove the common setup from the measured comparison
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Polar
open Finset
open scoped BigOperators
variable {χ : Type} [Fintype χ] [Nonempty χ] {N H v y σ τ err forward : ℝ}
    {out mid high full back credit : χ → ℝ}

omit [Nonempty χ] in
theorem Balanced.normalize {a : ℝ} (ha : 0 < a) (x : χ → ℝ) (u bill : ℝ)
    (hc : bill = a * (y * (N*v + σ) - 𝔼 d, credit d))
    (hmeas : (∑ c, (mid c + high c - bill)) + (∑ c, (mid c + high c - bill)) ≤
      ∑ c, (out c + full c + back c)) :
    Balanced N v y σ (fun c => (out c - x c)/a) (fun c => (mid c - x c)/a)
      (fun c => (high c - u)/a) (fun c => (full c - u)/a)
      (fun c => (back c - (x c + u))/a) credit := by
  have hl (c : χ) :
      (mid c - x c)/a + (high c - u)/a - (y * (N*v + σ) - 𝔼 d, credit d) =
        ((mid c + high c - bill) - (x c + u))/a := by
    rw [hc]
    field_simp
    ring
  have hr (c : χ) :
      (out c - x c)/a + (full c - u)/a + (back c - (x c + u))/a =
        ((out c + full c + back c) - 2*(x c + u))/a := by
    ring
  simp only [Balanced,hl,hr]
  simp only [Fintype.expect_eq_sum_div_card]
  rw [←sum_div,←sum_div,sum_sub_distrib,sum_sub_distrib (g:=fun c => 2*(x c + u)),←Finset.mul_sum,
    ←mul_div_assoc,←mul_div_assoc]
  gcongr
  linarith only [hmeas]

#print axioms Balanced.normalize

end ErdosWoods.Comparison.Orders.Tree.Polar
