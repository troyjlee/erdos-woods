import Three.Simplex.Strip

/-! # Triangle cut from the transverse strip at a low digit -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
open MeasureTheory Set
noncomputable section
namespace ErdosWoods.Three.Simplex

def triangle (A d : ℝ) : Set (ℝ × ℝ) :=
  {z | A < z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 < A+d}

theorem measurable_triangle (A d : ℝ) : MeasurableSet (triangle A d) := by
  unfold triangle
  measurability

theorem triangle_volume (A d : ℝ) (hd : 0 ≤ d) :
    volume (triangle A d) = ENNReal.ofReal (d^2/2) := by
  have h : A ≤ A+d := le_add_of_nonneg_right hd
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurable_triangle _ _)]
  have slice : ∀ x, volume (Prod.mk x ⁻¹' triangle A d) =
      (Ioc A (A+d)).indicator (fun y => ENNReal.ofReal (A+d-y)) x := by
    intro x
    by_cases hx : x ∈ Ioc A (A+d)
    · have eq : Prod.mk x ⁻¹' triangle A d = Ico 0 (A+d-x) := by
        ext y
        change A < x ∧ 0 ≤ y ∧ x+y < A+d ↔ 0 ≤ y ∧ y < A+d-x
        exact ⟨fun i => ⟨i.2.1,by linarith only [i.2.2]⟩,fun i => ⟨hx.1,i.1,by linarith only [i.2]⟩⟩
      rw [eq,Real.volume_Ico,sub_zero,indicator_of_mem hx]
    · have eq : Prod.mk x ⁻¹' triangle A d = ∅ := by
        ext y
        exact iff_of_false (fun he => hx ⟨he.1,by
          change A < x ∧ 0 ≤ y ∧ x+y < A+d at he
          linarith only [he.2.1,he.2.2]⟩) id
      rw [eq,measure_empty,indicator_of_notMem hx]
  have int : IntervalIntegrable (fun x : ℝ => A+d-x) volume A (A+d) :=
    (by fun_prop : Continuous (fun x : ℝ => A+d-x)).intervalIntegrable _ _
  have nn : 0 ≤ᵐ[volume.restrict (Ioc A (A+d))] fun x => A+d-x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact sub_nonneg.mpr hx.2
  simp_rw [slice]
  rw [lintegral_indicator measurableSet_Ioc,← ofReal_integral_eq_lintegral_ofReal int.1 nn,
    ← intervalIntegral.integral_of_le h, intervalIntegral.integral_comp_sub_left (fun y : ℝ => y)
      (A+d), sub_self,add_sub_cancel_left,integral_id]
  congr 1
  ring

theorem measurable_strip {I : Type} [Fintype I] (A δ d : ℝ) (b : I → ℝ) :
    MeasurableSet (strip A δ d b) := by
  unfold strip
  rw [Set.ofPred_and,Set.ofPred_forall]
  refine (MeasurableSet.iInter fun i => ?_).inter ?_
  · have g : Measurable (fun z : I → ℝ × ℝ => (z i).1 + (z i).2) := by fun_prop
    exact (measurableSet_le measurable_const g).inter (measurableSet_lt g measurable_const)
  · exact (by fun_prop : Measurable (fun z : I → ℝ × ℝ => fun i => b i - (z i).1))
      (measurable_region d)

end ErdosWoods.Three.Simplex
