import SpectralMarkHeight

/-!
# The determinant and the marked contribution in a full row sum
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount Filtration Filtration.Clip
open scoped Classical
variable {q : Ratio} {E : Type} [Field E] [NumberField E]
  (r : Radicals q.value E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) {n m K d Z C : ℕ}

open ErdosWoods.Comparison.Orders.Symmetric (J rank pivotSq)

def gram (n : ℕ) := -(∑ i ∈ range (n+1), log (n.choose i)) / 2

theorem trace_sum (n : ℕ) (t a : ℝ) :
    ∑ i ∈ range (n+1), Symmetric.q n t a i = n*t * Symmetric.rank n := by
  simpa [Symmetric.rank] using Symmetric.reversal n t a (fun _ => 1) (by simp)

theorem arch_sum {M : Pairing E} (hd : M.det ≠ 0) (n : ℕ) (t a : ℝ) :
    (∑ i : Rows n, Symmetric.q n t a i.val * (archPivot r.z M n i + 1)) =
    J n * a * (archHeight r.z (M 0) - archScalar M.det / 2) +
    n*t * (gram n + Symmetric.rank n) + Symmetric.rank n * n^2 * t * (archScalar M.det / 2) := by
  simp_rw [r.archPivot_eq hd]
  let d := archScalar M.det
  let h := archHeight r.z (M 0)
  erw [Fin.sum_univ_eq_sum_range (fun i =>
    Symmetric.q n t a i *
      ((2*(i:ℝ)-n)*h + ((n:ℝ)-i)*d - log (n.choose i)/2 + 1))]
  calc
    _ = (∑ i ∈ range (n+1), Symmetric.q n t a i * (2*i-n:ℝ)) * (h - d/2) +
        (∑ i ∈ range (n+1), Symmetric.q n t a i) * (n*d/2+1) -
        (∑ i ∈ range (n+1), Symmetric.q n t a i * log (n.choose i))/2 := by
      rw [sum_mul,sum_mul,← sum_add_distrib,sum_div,← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      ring
    _ = _ := by
      rw [Symmetric.linear_moment,trace_sum,Symmetric.binomial_reversal,gram]
      dsimp only [h,d]
      ring

namespace Settings
variable {A t} (V : Settings A t m K d Z C)

theorem row_eq (x : Board E F) (i : Rows (2*m)) :
    ((V.schedule r F).list m m x i:ℝ) =
    Symmetric.q (2*m) (V.trace F x.2) (F.main (r.cellLabel F x.1 x.2)) i.val := by
  rw [V.final_eq,Layout.offset,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have hh := V.B.common_enough V.enough F C (r.cellLabel F x.1 x.2)
  change F.main _ ≤ 2*V.trace F x.2 at hh
  change ((2*m*V.trace F x.2 - m*F.main _ + _ * F.main _:ℕ):ℝ) = _
  rw [show 2*m*V.trace F x.2 = m*(2*V.trace F x.2) by ring,← Nat.mul_sub]
  exact Symmetric.order_cast _ _ _ _ hh

#print axioms row_eq
end Settings
#print axioms arch_sum
end ErdosWoods.Comparison.Orders.Radicals
