import Three.Simplex.Content

/-! # The product of a simplex and a transverse strip -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Set
noncomputable section
namespace ErdosWoods.Three.Simplex

variable {I : Type} [Fintype I]

def strip (A δ d : ℝ) (b : I → ℝ) : Set (I → ℝ × ℝ) :=
  {w | (∀ i, A ≤ (w i).1 + (w i).2 ∧ (w i).1 + (w i).2 < A+δ) ∧
    (fun i => b i - (w i).1) ∈ region I d}

theorem strip_volume (A δ d : ℝ) (b : I → ℝ) (hδ : 0 ≤ δ) (hd : 0 ≤ d) :
    volume (strip A δ d b) =
      ENNReal.ofReal (δ^(Fintype.card I) * (d^(Fintype.card I)/((Fintype.card I).factorial:ℝ))) := by
  let T := (fun x : I → ℝ => b-x) ⁻¹' region I d
  let S : Set ((I → ℝ) × (I → ℝ)) :=
    {z | (∀ i, A ≤ z.1 i + z.2 i ∧ z.1 i + z.2 i < A+δ) ∧ z.1 ∈ T}
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ I
  have hT : MeasurableSet T := (by fun_prop : Measurable (fun x : I → ℝ => b-x)) (measurable_region d)
  have hS : MeasurableSet S := by
    refine MeasurableSet.inter ?_ (measurable_fst hT)
    change MeasurableSet {z : (I → ℝ) × (I → ℝ) | ∀ i, A ≤ z.1 i + z.2 i ∧ z.1 i + z.2 i < A+δ}
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    have h : Measurable (fun z : (I → ℝ) × (I → ℝ) => z.1 i + z.2 i) := by fun_prop
    exact (measurableSet_le measurable_const h).inter (measurableSet_lt h measurable_const)
  have he : strip A δ d b = e ⁻¹' S := rfl
  rw [he, (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ I).measure_preimage
    hS.nullMeasurableSet,Measure.volume_eq_prod, Measure.prod_apply hS]
  have hslice : ∀ x, volume (Prod.mk x ⁻¹' S) = T.indicator
      (fun _ => ENNReal.ofReal (δ^(Fintype.card I))) x := by
    intro x
    by_cases hx : x ∈ T
    · have hs : Prod.mk x ⁻¹' S = univ.pi fun i => Ico (A-x i) (A+δ-x i) := by
        ext y
        change ((∀ i, A ≤ x i + y i ∧ x i + y i < A+δ) ∧ x ∈ T) ↔ _
        simp only [hx,and_true,mem_univ_pi,mem_Ico]
        exact forall_congr' fun _ => by constructor <;> rintro ⟨hu,hv⟩ <;>
          constructor <;> linarith only [hu,hv]
      rw [hs,volume_pi_pi,indicator_of_mem hx]
      simp only [Real.volume_Ico,sub_sub_sub_cancel_right,add_sub_cancel_left,Finset.prod_const,
        Finset.card_univ,ENNReal.ofReal_pow hδ]
    · have hs : Prod.mk x ⁻¹' S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ h => hx h.2
      rw [indicator_of_notMem hx,hs,measure_empty]
  simp_rw [hslice]
  have hv : volume T = volume (region I d) :=
    (volume.measurePreserving_sub_left b).measure_preimage (measurable_region d).nullMeasurableSet
  rw [lintegral_indicator hT,setLIntegral_const,hv,← content _ d hd,
    ENNReal.ofReal_mul (pow_nonneg hδ _)]

end ErdosWoods.Three.Simplex
