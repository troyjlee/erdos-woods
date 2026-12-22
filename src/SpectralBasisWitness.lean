import SpectralDirectFace
import SpectralPivotBasis

/-!
# Read pivot bases as integral witnesses at the selected prime
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix Filter
open scoped Classical
variable {E R : Type} [Field E] [NumberField E] [Fintype R] [LinearOrder R]
  {q : R → ℕ} {M C : Matrix R R (𝓞 E)} {i k : R} {s : Finset R} {t : ℝ}

open Tree.Sweep
variable {f : R ≃ R} (D : PivotBasis M q f C)
include D

omit [NumberField E] in
theorem PivotBasis.witness {p : Nat.Primes}
    (h : ∀ i, |(Algebra.norm ℤ (C i i):ℝ)| < p.val) :
    Tensor.Witness p M earlier q (q ∘ f) := by
  intro i _
  refine ⟨fun j => (if i = j then C i i else 0) - C i j,C i i,D.diag i,h i,?_,?_⟩
  · intro j hj
    simp only [earlier,mem_filter,mem_univ,true_and] at hj
    rcases eq_or_lt_of_le (le_of_not_gt hj) with rfl|hlt
    · simp
    · simp [hlt.ne,D.lower hlt]
  · intro k hk
    have he := D.active i k hk
    rw [mul_apply] at he
    simp [sub_mul,sum_sub_distrib,he]

#print axioms PivotBasis.witness

end ErdosWoods.Comparison.Orders.Metric
