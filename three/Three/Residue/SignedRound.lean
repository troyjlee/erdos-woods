import P.M89781
import P.M95519
import P.M88990

/-!
# Signed rounding on a finite chain

Averaging the position of a unit grid recovers the integral of
any real-valued step cost which vanishes on the extremes. This
extends the positive-cost argument in Project 11 (P.M88990).
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w357961 w357961.w080701 w903466
open MeasureTheory Set w560912

theorem signed_round {L : Type} [w694147 L] {y : w560912 L}
    (hy : (range y.step).Finite) (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∃ θ ∈ Ico (0 : ℝ) 1, ∫ a, χ ((y.v189190 1 θ one_pos).step a) ≤ ∫ a, χ (y.step a) := by
  obtain ⟨R, hR⟩ := w508773 hy
  obtain ⟨r, hr⟩ := exists_nat_ge (R + 2)
  let g : ℝ → ℝ := fun u => χ (y.step u)
  have hg : Integrable g := w517048 hy χ h₀ h₁
  let T := Finset.Ioc (-(r : ℤ)) r
  let G : ℝ → ℝ := fun u => ∑ i ∈ T, g (u + i)
  have hi : ∀ i : ℤ, IntegrableOn (fun u => g (u + i)) (Ico 0 1) :=
    fun i => (hg.comp_add_right i).integrableOn
  have mean : ∫ u in Ico 0 1, G u = ∫ u, g u := by
    unfold G
    rw [integral_finsetSum _ fun i _ => hi i]
    simp only [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    refine HasSum.unique (hasSum_sum_of_ne_finset_zero fun m hm => ?_)
      hg.hasSum_intervalIntegral_comp_add_int
    rw [intervalIntegral.integral_of_le zero_le_one]
    suffices ∀ u ∈ Ioc (0:ℝ) 1, g (u + m) = 0 by
      exact setIntegral_eq_zero_of_forall_eq_zero this
    intro u hu
    simp only [T, Finset.mem_Ioc, not_and] at hm
    unfold g
    rcases le_or_gt m (-(r : ℤ)) with h | h
    · have b : (m:ℝ) ≤ -(r:ℝ) := by exact_mod_cast h
      rw [hR.low _ (by linarith only [hu.2, b, hr]), h₁]
    · have b : (r:ℝ) < m := by exact_mod_cast lt_of_not_ge (hm h)
      rw [hR.high _ (by linarith only [hu.1, b, hr]), h₀]
  obtain ⟨u, hu, le⟩ := exists_le_setAverage (μ := volume) (s := Ico (0 : ℝ) 1) (f := G)
    (by simp) (by simp) (integrable_finsetSum _ fun i _ => hi i)
  refine ⟨u, hu, ?_⟩
  have sum := (w558228 one_pos hR hu).w266065 one_pos χ h₀ h₁ (r:=r) (by linarith)
  simp only [w328518] at sum
  rw [integral_sub_right_eq_self (fun a => χ ((y.v189190 1 u one_pos).step a))] at sum
  rw [setAverage_eq, mean] at le
  rw [sum, one_mul]
  apply le_trans _ (show G u ≤ ∫ a, χ (y.step a) by simpa [g] using le)
  exact le_of_eq (Finset.sum_congr rfl fun i _ => by simp [g])

end ErdosWoods.Three.Residue
