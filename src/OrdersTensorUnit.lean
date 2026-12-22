import OrdersTensorRows

/-! # Integral inverse for a change of basis on each factor -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Sweep
open OAI.NumberTheory.Beal Cone ProbeCalculus Filter Finset
open NumberField Real
open scoped Classical

namespace Tensor
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    {R Y : Λ → Type} [∀ l, Fintype (R l)] [∀ l, Fintype (Y l)]
variable {K : Type} [Field K] [NumberField K]
variable {M : ∀ l, Matrix (R l) (Y l) (𝓞 K)} {p : ∀ l, R l → Finset (R l)}
variable {w : ∀ l, Y l → ℝ} {D : ∀ l, R l → Emb K → ℝ}
variable {idx : ∀ l, R l → ℕ} {d : ∀ l, R l → ℝ}


variable {A : Λ → Type} [∀ l, Fintype (A l)]
    {O : Type} [CommSemiring O]

omit [∀ l, Fintype (Y l)] [∀ l, Fintype (A l)] in
theorem mul (N : ∀ l, Matrix (A l) (R l) O) (M : ∀ l, Matrix (R l) (Y l) O) :
    box N * box M = box (fun l => N l * M l) := by
  ext i j
  simp only [box,Matrix.mul_apply,Matrix.of_apply]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun k _ => Finset.prod_mul_distrib.symm

omit [DecidableEq Λ] [∀ l, Fintype (Y l)] in
theorem one [∀ l, DecidableEq (Y l)] :
    box (fun l => (1 : Matrix (Y l) (Y l) O)) = 1 := by
  ext i j
  by_cases h : i = j
  · subst j; simp [box]
  · obtain ⟨l,hl⟩ := Function.ne_iff.mp h
    simp only [box,Matrix.of_apply,Matrix.one_apply_ne h]
    exact prod_eq_zero (mem_univ l) (Matrix.one_apply_ne hl)

omit [∀ l, Fintype (Y l)] in
theorem inverse [∀ l, DecidableEq (Y l)]
    (N : ∀ l, Matrix (Y l) (R l) O) (M : ∀ l, Matrix (R l) (Y l) O)
    (h : ∀ l, N l * M l = 1) :
    box N * box M = 1 := by
  rw [mul,funext h,one]

#print axioms inverse
end Tensor
end ErdosWoods.Comparison.Orders.Tree.Sweep
