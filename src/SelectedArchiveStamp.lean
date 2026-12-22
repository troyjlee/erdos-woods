import SelectedArchiveCarriage
import SpectralDeterminant
import SpectralTruncate
import SpectralMarkedTotal
import SpectralMeanMoment

/-! # Descending the determinant term of every sampled channel -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals.Archive
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral (Size)
open ErdosWoods.Comparison.Orders.Symmetric (interaction)
open Discount
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    (v : FinPlace E) {s : Size} (A : Layout s) (Q : Prism v.resPrime E)
    {C : Finset ℝ} (Y : Haar.Division (Haar.base v.resPrime) C)
    {γ : Type} (w : Board E A → γ → ℕ) {B : Band}
    {g : Gal(E/ℚ)} {i : ℕ} {I : A.Piece} {z : Slot v.resPrime E}
open Selected Filter

def charge (f : Board E A → E) :=
  totalOn A (fun x => -Real.log (v.abv (x.1 (f x))))

theorem loss_exact (f : Board E A → E) (sub : A.panelCuts v.resPrime ⊆ C) :
    (∑ B ∈ Y.parts, B.width * scalarLoss v A f B) = charge v A f := by
  rw [charge,totalOn]
  simp only [scalarLoss,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [← A.estimate_periodic _ _ Y sub,Haar.Division.estimate]
  refine sum_congr rfl fun B hB => ?_
  rw [←periodic_hits A (one_sample v Y hB)]
  simp only [mul_sum]
  refine sum_congr rfl fun I _ => sum_congr rfl fun i _ => ?_
  rw [Jet.shiftedValue, location_emb,emb_norm,inv_inv]

omit [IsGalois ℚ E] in
theorem scalar_auto (a : E) (σ : Gal(E/ℚ)) :
    archScalar (σ a) = archScalar a := by
  unfold archScalar
  rw [arch_embedding_sum (fun w : InfinitePlace E => log (w (σ a))),
    arch_embedding_sum (fun w : InfinitePlace E => log (w a))]
  exact congrArg (fun x : ℝ => x / Module.finrank ℚ E)
    ((Readings.twistEmbedding σ).sum_comp (fun τ : E →+* ℂ => log ‖τ a‖))

omit [IsGalois ℚ E] in
theorem charge_all (f : Board E A → E) :
    ∀ᶠ S : Finset ℕ in atTop, (∑ v ∈ points E S, v.place.weight * charge v A f) =
      totalOn A fun x => archScalar (f x) := by
  filter_upwards [eventually_all.mpr (fun x : Board E A => archScalar_sum (x.1 (f x)))]
    with S hs
  simp only [charge,totalOn,Layout.average,mul_sum,←mul_assoc,mul_neg]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun I _ => ?_
  rw [←sum_mul,sum_neg_distrib,←hs (g,I),scalar_auto]

#print axioms loss_exact
#print axioms charge_all
end ErdosWoods.Comparison.Orders.Radicals.Archive
