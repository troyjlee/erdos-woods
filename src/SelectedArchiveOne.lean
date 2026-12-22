import SelectedArchiveWindfall
import SelectedArchiveFits
import SelectedArchiveEarn
import SpectralSession

/-! # Realization of one active panel in the simultaneous comparison -/

set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount
open scoped Classical
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) (n : ℕ)
open ErdosWoods.Comparison.Orders.Symmetric (J rank)
open Filtration Filtration.Clip
open Filter
open scoped Topology
variable {L H N m K d Z C : ℕ} {f : ℕ → ℝ} {B : Finset ℕ}

variable {A t} {p : ℕ}
namespace Settings
variable (V : Settings A t m K d Z C)
namespace Presentation
variable {V r F n}
variable (P : V.Presentation r F (frequencyCost F) n p)

open Haar (sample sampleShift)
variable {v} {D : DualPair v.resPrime r.coeff.val.toRingHom} {Ω : Band}
    (L₀ : r.Sampled v D Ω s)
    (b₀ : Index P.plan.process.grade → Jet.Initial D.Q)
    {i : ℕ} {I : F.Piece} (g : Gal(E/ℚ))


variable {cuts : Finset ℝ}
  (Y : Haar.Division (Haar.base v.resPrime) cuts)
  {b : P.plan.In → ℝ} (R : P.Rigged b)
open Tree.Polar
variable {a : 𝓞 E} {t₀ : Index P.plan.process.grade → ℝ}
  {u : ℝ} {hu : 0 ≤ u} (J₀ : P.Session v D Ω hu t₀ (1*a))

def volumeAt (R : P.Rigged b) (H : ℕ) (v : FinPlace E)
    (D : DualPair v.resPrime r.coeff.val.toRingHom)
    (t₀ : Index P.plan.process.grade → ℝ) (u : ℝ) (Ω : Band) :=
  P.intake v D Ω t₀ u - Archive.scalarLoss v F (P.stamp R H) Ω

theorem one_panel (hΩ : Ω ∈ Y.parts) (ha : a ≠ 0)
    (hc : ∀ x, Nonempty ((P.augmented R x).Integral 1 a R.Y))
    (hw : ∀ x i, P.loadAt x i ≤ H)
    {b₀ : Budget v.resPrime} {q : ℝ}
    (hz : ∀ i, J₀.z i ≤ q) (he : Ω.hi*q ≤ b₀.energy)
    (hn : 2*H ≤ b₀.n) (hs : F.last ≤ b₀.shifts)
    (hp : ∀ i, let W := P.stages J₀.L₀ J₀.b₀ i
       2*(P.Dimensions i * W.main.length + W.offset.length) ≤ b₀.n) :

    (P.threads v D.Q Y).Triangulated R.Y (P.basisMatrix (r.integralFrame v).direct)
      (increments (P.localFlags hu v) t₀) b₀ Ω q (P.volumeAt R H v D t₀ u Ω)
      (Archive.slots v F Ω) := by
  obtain ⟨W,⟨Z⟩,h⟩ := P.lift_one J₀.L₀ J₀.b₀ Y R hΩ hc
  have h₁ := one_sample v Y hΩ
  refine (P.threads v D.Q Y).triangulated_of_field
    (a:=Ω) (t:=fun _ => q) (u:=P.volumeAt R H v D t₀ u) (S:=Archive.slots v F)
    hΩ W one_ne_zero ha Z ?_ (P.stages_gauges J₀.L₀ J₀.b₀ hu) hn ?_ ?_
    (P.stages_in J₀.L₀ J₀.b₀ h₁) hp he
    J₀.z J₀.hz hz J₀.hc J₀.nonneg J₀.gap J₀.taps
  · rw [Jet.Stage.FieldLifts.gain,h H,volumeAt]
    exact sub_le_sub J₀.total le_rfl
  · intro i j hj
    rw [threads,Archive.depth v F D.Q Y P.loadAt hΩ hj]
    exact hw ..
  · intro z hz
    exact (Archive.short v F hz).le.trans hs

#print axioms one_panel
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
