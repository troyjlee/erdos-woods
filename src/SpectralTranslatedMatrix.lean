import SpectralOppositeBudget
import SpectralMeanMoment
import SpectralPivotBasis

/-!
# Transport the graph matrices and their readings by a field automorphism
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix Filter
open scoped Classical
variable {E R : Type} [Field E] [NumberField E] [Fintype R] [LinearOrder R]
  {q : R → ℕ} {M C : Matrix R R (𝓞 E)} {i k : R} {s : Finset R} {t : ℝ}

variable (σ : Gal(E/ℚ)) (W : Matrix R R (𝓞 E)) (S : R → ℝ)

open Radicals.Readings
theorem translated_det (hm : W.det = 1) : (σ • W).det = 1 := by
  let f := MulSemiringAction.toRingEquiv (Gal(E/ℚ)) (𝓞 E) σ
  change (f.mapMatrix W).det = 1
  rw [←f.map_det,hm,map_one]

omit [LinearOrder R] [Fintype R] in
theorem translated_short (h : Short W t) : Short (σ • W) t := by
  intro τ i j
  exact h (τ.comp σ.toRingHom) i j

theorem PivotBasis.translated {f : R ≃ R} (h : PivotBasis M q f C) :
    PivotBasis (σ • M) q f (σ • C) := by
  let e := MulSemiringAction.toRingEquiv (Gal(E/ℚ)) (𝓞 E) σ
  constructor
  · intro i j hij
    change e (C i j) = 0
    rw [h.lower hij,map_zero]
  · intro i
    change e (C i i) ≠ 0
    exact (map_ne_zero_iff e e.injective).mpr (h.diag i)
  intro i k hk
  change (e.mapMatrix C * e.mapMatrix M) i k = 0
  rw [←map_mul]
  change e ((C*M) i k) = 0
  rw [h.active i k hk,map_zero]

theorem translated_logs :
    Opposite.logs (σ • W) S = Opposite.logs W S := by
  funext i
  exact Equiv.sum_comp (twistEmbedding σ) (fun τ => gs (weighted W S τ) earlier i)

#print axioms translated_det
#print axioms translated_short
#print axioms PivotBasis.translated
#print axioms translated_logs

end ErdosWoods.Comparison.Orders.Metric
