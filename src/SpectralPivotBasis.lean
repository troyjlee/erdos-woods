import SpectralMidpointGain

/-!
# Make a single triangular matrix of witnesses for all jet layers
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix Filter
open scoped Classical
variable {K R X : Type} [CommRing K] [IsDomain K] [Fintype R] [LinearOrder R]
  {M C : Matrix R R K} {v : X → K →+* ℂ} {t : ℝ} {w h : R → ℝ} {H : ℝ}
variable {A T B D : Matrix R R K} {q : R → ℕ} {f : R ≃ R}

structure PivotBasis (M : Matrix R R K) (q : R → ℕ) (f : R ≃ R)
    (B : Matrix R R K) : Prop where
  lower : B.IsLowerTriangular
  diag : ∀ i, B i i ≠ 0
  active : ∀ i k, q k < q (f i) → (B*M) i k = 0

theorem PivotBasis.regular (d : PivotBasis M q f B) : B.det ≠ 0 := by
  rw [det_of_isLowerTriangular _ d.lower]
  exact prod_ne_zero_iff.mpr fun i _ => d.diag i

theorem pivot_basis (b : ∀ i, q (f i) ≠ 0 →
    ∃ (z : R → K) (d : K), d ≠ 0 ∧ (∀ j, ¬ j < i → z j = 0) ∧
      ∀ k, q k < q (f i) → d*M i k = ∑ j, z j*M j k) :
    ∃ B, PivotBasis M q f B := by
  have aux (i : R) : ∃ (z : R → K) (d : K), d ≠ 0 ∧ (∀ j, ¬ j < i → z j = 0) ∧
      ∀ k, q k < q (f i) → d*M i k = ∑ j, z j*M j k := by
    by_cases hi : q (f i) = 0
    · refine ⟨0,1,one_ne_zero,fun _ _ => rfl,fun k hk => ?_⟩
      omega
    exact b i hi
  choose z d hd hz he using aux
  refine ⟨Matrix.of fun i j => (if i = j then d i else 0) - z i j,?_,?_,?_⟩
  · intro i j h
    change i < j at h
    simp [h.ne,hz i j h.not_gt]
  · intro i
    simp [hz i i]
    exact hd i
  · intro i k hk
    simp [mul_apply,sub_mul,sum_sub_distrib,he i k hk]

#print axioms pivot_basis

end ErdosWoods.Comparison.Orders.Metric
