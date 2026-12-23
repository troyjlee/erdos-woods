import P.M31764

/-!
# Euclidean volume for a simplex with a sum constraint

Disintegration in the first coordinate gives the exact normalizing factor.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open MeasureTheory
namespace ErdosWoods.Three.Simplex

variable {I : Type} [Fintype I]

def region (I : Type) [Fintype I] (d : ℝ) : Set (I → ℝ) :=
  {z | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ d}

private theorem measurableAll {X : Type} [MeasurableSpace X] {f : I → X → Prop}
    (h : ∀ i, MeasurableSet {x | f i x}) : MeasurableSet {x | ∀ i, f i x} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h

theorem measurable_region (d : ℝ) : MeasurableSet (region I d) :=
  (measurableAll fun i => measurableSet_le measurable_const
    (measurable_pi_apply i)).inter (measurableSet_le (by fun_prop : Measurable (fun z : I → ℝ => ∑ i, z i)) measurable_const)

private theorem slice (n : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    d^(n+1) / ((n+1).factorial : ℝ) =
      ∫ x in Set.Icc 0 d, (d-x)^n / (n.factorial:ℝ) := by
  rw [← restrict_Ioc_eq_restrict_Icc,integral_div,← intervalIntegral.integral_of_le hd,
    intervalIntegral.integral_comp_sub_left (fun y : ℝ => y^n) d,
    sub_self, sub_zero,integral_pow,Nat.factorial_succ]
  push_cast
  rw [zero_pow (by omega : n+1 ≠ 0)]
  rw [sub_zero,div_div]

private theorem content_fin (n : ℕ) (d : ℝ) (hd : 0 ≤ d) :
    ENNReal.ofReal (d^n / (n.factorial:ℝ)) = volume (region (Fin n) d) := by
  induction n generalizing d with
  | zero =>
    have eq : region (Fin 0) d = Set.univ := by
      ext
      simp [region,hd]
    rw [eq,Measure.volume_pi_eq_dirac]
    simp
  | succ n ih =>
    let S := {q : ℝ × (Fin n → ℝ) | q.1 ∈ Set.Icc 0 d ∧ q.2 ∈ region (Fin n) (d-q.1)}
    have hs : MeasurableSet S := by
      refine (measurable_fst measurableSet_Icc).inter (MeasurableSet.inter ?_ ?_)
      · exact measurableAll fun i =>
          measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_snd)
      · exact measurableSet_le (by fun_prop) (measurable_const.sub measurable_fst)
    have hs' : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0) ⁻¹' S =
        region (Fin (n+1)) d := by
      ext f
      change f 0 ∈ Set.Icc 0 d ∧ (fun j => f (Fin.succAbove 0 j)) ∈ region _ (d-f 0) ↔
        f ∈ region _ d
      simp only [Fin.succAbove_zero,region,Set.mem_ofPred_eq,Fin.forall_fin_succ,
        Fin.sum_univ_succ f,Set.mem_Icc]
      constructor
      · rintro ⟨⟨a,-⟩,b,c⟩
        exact ⟨⟨a,b⟩,by linarith only [c]⟩
      · rintro ⟨⟨a,b⟩,c⟩
        have h := Finset.sum_nonneg (s := Finset.univ) (fun i _ => b i)
        exact ⟨⟨a,by linarith only [c,h]⟩,b,by linarith only [c]⟩
    rw [← hs']
    rw [(volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).measure_preimage
      hs.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_apply hs, slice _ hd]
    have int : IntervalIntegrable (fun x : ℝ => (d-x)^n / (n.factorial:ℝ)) volume 0 d :=
      (by fun_prop : Continuous (fun x : ℝ => (d-x)^n / (n.factorial:ℝ))).intervalIntegrable _ _
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc 0 d)] fun x => (d-x)^n / (n.factorial:ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact div_nonneg (pow_nonneg (sub_nonneg.mpr hx.2) _) (Nat.cast_nonneg _)
    rw [ofReal_integral_eq_lintegral_ofReal (by rw [← restrict_Ioc_eq_restrict_Icc]; exact int.1) hnn, ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Set.Icc 0 d
    · rw [Set.indicator_of_mem hx]
      rw [ih (d-x) (sub_nonneg.mpr hx.2)]
      congr 1
      ext z
      exact ⟨fun h => ⟨hx,h⟩,And.right⟩
    · rw [Set.indicator_of_notMem hx]
      have eq : Prod.mk x ⁻¹' S = ∅ := by
        ext z
        exact iff_of_false (fun h => hx h.1) id
      rw [eq,measure_empty]

theorem content (I : Type) [Fintype I] (d : ℝ) (hd : 0 ≤ d) :
    ENNReal.ofReal (d^(Fintype.card I) / ((Fintype.card I).factorial:ℝ)) =
      volume (region I d) := by
  let e := Fintype.equivFin I
  rw [← (volume_measurePreserving_piCongrLeft (fun _ : I => ℝ) e.symm).measure_preimage
    (measurable_region d).nullMeasurableSet]
  rw [content_fin _ _ hd]
  congr 1
  ext f
  let g := MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) e.symm f
  have eq : ∀ i, g (e.symm i) = f i := fun i => by
    simp [g,MeasurableEquiv.coe_piCongrLeft]
  change f ∈ region _ d ↔ g ∈ region _ d
  simp only [region,Set.mem_ofPred_eq,← e.symm.sum_comp g]
  rw [← e.symm.forall_congr_right]
  simp only [eq]

end ErdosWoods.Three.Simplex
