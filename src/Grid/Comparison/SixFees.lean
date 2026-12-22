module

public import Grid.Comparison.SixMoney
public import Grid.Comparison.SixInfinityChecks
public import Grid.Comparison.SixFiniteChecks

/-!
# The full quadratic fee and the calibrated row cost

Both components use the normalization of the two-column inequality.
The upper bound includes the loss in replacing log Z by log b.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral

noncomputable def phi (s : Size) : ℝ := Infinity.total s + Finite.total s

theorem fee_test (s : Size) : Infinity.ceiling s + Finite.ceiling s ≤ feeLimit s := by
  cases s <;> decide +kernel

theorem phi_bound (s : Size) : phi s ≤ (feeLimit s:ℝ) := by
  have h := (Rat.cast_le (K:=ℝ)).mpr (fee_test s)
  rw [Rat.cast_add] at h
  exact (add_le_add (Infinity.certified s) (Finite.certified s)).trans h

theorem calibrated (s : Size) :
    (factor:ℝ) * (phi s + arch s - shared s + gain s / 10^10) ≤
      (Thousand.catalog s).cost := cost_bound s (phi_bound s)

#print axioms calibrated
end ErdosWoods.Comparison.Four.Spectral
