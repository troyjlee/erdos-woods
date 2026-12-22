import SelectedCuts

/-!
# Reassembling the finite Haar partition

The [lo,hi) convention for tests and the (lo,hi] convention for
interval integrals agree because the endpoints have zero measure.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Haar
open MeasureTheory OAI.NumberTheory.Beal
open ErdosWoods.Comparison.Four.Spectral
open scoped Classical

variable {B I : Band} {C : Finset ℝ} {f g : ℝ → ℝ} {v : ℝ}

theorem total_iff_ico : Total I.lo I.hi f v ↔
    IntegrableOn (fun z => f z / z^2) (I : Set ℝ) ∧ (∫ z in (I : Set ℝ), f z / z^2) = v := by
  rw [Band.coe_eq, integral_Ico_eq_integral_Ioc]
  have hv : weightIntegral f I.lo I.hi = ∫ z in Set.Ioc I.lo I.hi, f z / z^2 :=
    intervalIntegral.integral_of_le I.lt.le
  rw [← hv,← intervalIntegrable_iff_integrableOn_Ico_of_le I.lt.le]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.1,h.2⟩⟩

theorem Total.onPanel (hf : Total I.lo I.hi f v) (h : ∀ z ∈ I, f z = g z) :
    Total I.lo I.hi g v := by
  rw [total_iff_ico] at *
  have he : (fun z => f z / z^2) =ᵐ[MeasureTheory.volume.restrict (I : Set ℝ)]
      fun z => g z / z^2 :=
    (ae_restrict_mem (show MeasurableSet (I : Set ℝ) from measurableSet_Ico)).mono
      fun z hz => congrArg (· / z^2) (h z hz)
  exact ⟨hf.1.congr he,(integral_congr_ae he).symm.trans hf.2⟩

theorem Total.constant (I : Band) (x : ℝ) :
    Total I.lo I.hi (fun _ => x) (x * I.width) :=
  ⟨.of_continuous I.pos I.lt.le continuous_const,weightIntegral_const I.pos I.lt.le x⟩

namespace Division

variable (R : Division B C)

theorem cover_eq : (⋃ I ∈ R.parts, (I : Set ℝ)) = (B : Set ℝ) := by
  ext x
  rw [Set.mem_iUnion₂]
  refine ⟨fun ⟨I,hI,hx⟩ => R.under I hI hx,fun hx => ?_⟩
  obtain ⟨I,hI,hi⟩ := R.cover x hx
  exact ⟨I,hI,hi⟩

theorem total (a : Band → ℝ) (h : ∀ I ∈ R.parts, Total I.lo I.hi f (a I)) :
    Total B.lo B.hi f (∑ I ∈ R.parts, a I) := by
  have hf := fun I hI => (total_iff_ico.mp (h I hI)).1
  rw [total_iff_ico,← R.cover_eq]
  refine ⟨integrableOn_finset_iUnion.mpr hf,?_⟩
  rw [integral_biUnion_finset _ (s := fun I : Band => (I : Set ℝ)) (fun _ _ => measurableSet_Ico)
    (fun I hi J hj => R.apart I hi J hj) hf]
  exact Finset.sum_congr rfl fun I hI => (total_iff_ico.mp (h I hI)).2

theorem flat (a : Band → ℝ) (h : ∀ I ∈ R.parts, ∀ z ∈ I, f z = a I) :
    Total B.lo B.hi f (∑ I ∈ R.parts, a I * I.width) :=
  R.total _ fun I hI => (Total.constant I _).onPanel fun z hz => (h I hI z hz).symm

theorem widths : (∑ I ∈ R.parts, I.width) = B.width := by
  have h : Total B.lo B.hi (fun _ => 1) (∑ I ∈ R.parts, 1 * I.width) :=
    R.flat (fun _ => (1:ℝ)) fun _ _ _ _ => rfl
  simpa only [one_mul] using h.value.symm.trans (Total.constant B 1).value

end Division
end ErdosWoods.Comparison.Orders.Haar
