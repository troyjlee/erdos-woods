import SpectralActivePrice
import SpectralBatchPrice
import OrdersRawRise
import OrdersC1

/-!
# A price bound for the raw coordinates at one selected leaf
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral (Size)
open Selected Discount Filtration Cascade
open scoped Classical BigOperators
variable {E : Type} [Field E] [NumberField E] {s : Size} {F : Layout s}
  {L : Tree.Shape} {κ e η δ Y t : ℝ}
namespace Active

open ErdosWoods.Comparison.Orders.Tree Cone WindowPrice Filter
open scoped Topology
variable [IsGalois ℚ E] (u : Board E F → ℕ) (l : L.Leaf)

def fee (Y : ℝ) :=
  (Cost.form (frequencyCost F) u +
    boardMass F (Function.curry u) * (Y + log (2*π*exp 1)/2)) / L.share l

def Fits (e Y δ : ℝ) :=
  ∃ a : Readings (label u) (bands u (show 0 < L.share l by unfold Shape.share; positivity)),
    a.Fits e Y δ

theorem eventually_fits {t : ℚ} (r : Radicals t E) {ι : Type} {f : Filter ι}
    {e Y : ι → ℝ} (hd : 0 < δ) (he : Tendsto e f (𝓝 0))
    (ht : Tendsto (fun i => e i * Y i) f (𝓝 0)) (hy : Tendsto Y f atTop) :
    ∀ᶠ i in f, Fits u l (e i) (Y i) δ := by
  obtain ⟨a,ha⟩ := Readings.along r
    (separated u (show 0 < L.share l by unfold Shape.share; positivity)) hd
  exact (ha he ht hy).mono (fun _ h => ⟨a,h⟩)

variable {X b : Type} [Fintype X] [Fintype b] {A : Env X}
    {I : Sector} {q : Direction η L I} (z : Raw E b A q)
    (hk : 0 < κ) (he : 0 ≤ e)

omit [IsGalois ℚ E] in
theorem scaled (D : Band) :
    (pad (D.scale (L.share l) (by unfold Shape.share; positivity)) e he).scale κ hk =
      Circuit.markerBand (D.scale κ hk) l he := by
  apply Band.ext <;> simp only [Circuit.markerBand,pad,Band.lo_scale,Band.hi_scale] <;> ring

def lines (t : ℝ) :=
  ∑ i : Slots u, z.line l (label u i)⁻¹ (Circuit.markerBand (i.val.2.val.scale κ hk) l he) t

def Energy (Y : ℝ) :=
  (𝔼 k, Readings.energy (fun x => (z.val l k x:E))) ≤ exp Y^2

theorem funded [Nonempty b] (hu : ∀ x, u x ≤ 1) (h : Fits u l e Y δ)
    (hp : Energy l z Y) (t : ℝ) :
    Funded hk (lines u l z hk he t) (I.mass * (Fintype.card b * (fee u l Y + δ))) := by
  obtain ⟨a,ha⟩ := h
  have h' := a.funded he hk (z.typed l) (fun _ _ => t) ha hp
  rw [price u _ hu,length u _ hu,q.same_mass,div_mul_eq_mul_div,←add_div] at h'
  simp only [Readings.groupTest,bands,scaled] at h'
  exact h'

#print axioms funded
end Active

end ErdosWoods.Comparison.Orders.Radicals
