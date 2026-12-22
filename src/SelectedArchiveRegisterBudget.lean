import SelectedArchiveWing

/-! # Extract a single reserve budget before the marker and prefix depths are chosen -/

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

def windfallAt (R : P.Rigged b) (H : ℕ) (v : FinPlace E)
    (D : DualPair v.resPrime r.coeff.val.toRingHom) {cuts : Finset ℝ}
    (Y : Haar.Division (Haar.base v.resPrime) cuts)
    (t₀ : Index P.plan.process.grade → ℝ) (u : ℝ) :=
  P.windfall R H v D.Q Y (fun Ω => P.intake v D Ω t₀ u)

theorem report [LinearOrder (Jets.Slot v.resPrime E)] (ha : a ≠ 0)
    (hc : ∀ x, Nonempty ((P.augmented R x).Integral 1 a R.Y))
    (hw : ∀ x i, P.loadAt x i ≤ H)
    (hs : ∀ Ω ∈ Y.parts, Nonempty (P.Session v D Ω hu t₀ (1*a))) :
    Nonempty (Report (P.threads v D.Q Y) R.Y (P.basisMatrix (r.integralFrame v).direct)
      (increments (P.localFlags hu v) t₀) (P.windfallAt R H v D Y t₀ u) H) := by
  let Z₁ (Ω : Band) (hΩ : Ω ∈ Y.parts) := Classical.choice (hs Ω hΩ)
  let inc := increments (P.localFlags hu v) t₀

  have hz : ∀ᶠ q : ℝ in atTop, ∀ Ω : Y.parts, ∀ i, (Z₁ Ω Ω.2).z i ≤ q :=
    eventually_all.mpr fun Ω => eventually_all.mpr fun i => eventually_ge_atTop _
  have hn : ∀ᶠ N : ℕ in atTop, ∀ Ω : Y.parts, ∀ i,
      let W := P.stages (Z₁ Ω Ω.2).L₀ (Z₁ Ω Ω.2).b₀ i
      2 * (P.Dimensions i * W.main.length + W.offset.length) ≤ N :=
    eventually_all.mpr fun Ω => eventually_all.mpr fun i => eventually_ge_atTop _
  have hi : ∀ᶠ q : ℝ in atTop, ∀ i, inc i ≤ q :=
    eventually_all.mpr fun i => eventually_ge_atTop _
  obtain ⟨q,⟨⟨hz,hc₁⟩,hi⟩,hq⟩ :=
    (((hz.and (Archive.room v F D.Q Y P.loadAt)).and hi).and (eventually_ge_atTop 0)).exists
  obtain ⟨N,hn,hN⟩ := (hn.and (eventually_ge_atTop (2*H))).exists
  obtain ⟨Ω,hΩ,_⟩ := Y.cover _ (Haar.base v.resPrime).lo_mem
  obtain ⟨ℓ,hl⟩ := (P.threads v D.Q Y).finite_precision (fun _ => q)
  refine ⟨⟨q,ℓ,N,F.last,Archive.slots v F,P.volumeAt R H v D t₀ u,
    hq,(Z₁ Ω hΩ).nonneg,hi,?_,?_,hl,Archive.enclosed v F D.Q Y P.loadAt,?_,?_,?_⟩⟩

  · simp only [windfallAt,windfall,volumeAt,P.thread_fee]
    exact le_rfl
  · intro B hB i
    rw [threads,Archive.channels,Jet.Channels.booked_contacts]
    exact hc₁ B hB i
  · exact fun hs hn => Archive.covers v F D.Q Y P.loadAt hw hs (hN.trans hn)
  · exact fun l _ _ h => Archive.fits v F D.Q Y P.loadAt l hw h
  · intro b₀ hs hp B hB he
    exact P.one_panel Y R (Z₁ B hB) hB ha hc hw (hz ⟨B,hB⟩) he
      (hN.trans hp) hs (fun i => (hn ⟨B,hB⟩ i).trans hp)

#print axioms report
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
