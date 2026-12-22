import SpectralCurrentPrice

/-!
# One gauge threshold for every copy of the entire packet family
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

theorem thresholds {t : ℚ} (r : Radicals t E) (hd : 0 < δ) :
    ∀ᶠ B : ℝ in atTop, ∀ e Y, 0 ≤ e → B ≤ Y → e * Y ≤ B⁻¹ → Fits u l e Y δ := by
  by_contra h
  have get (M : ℝ) : ∃ B : ℝ, max 1 M ≤ B ∧
      ∃ e Y, 0 ≤ e ∧ B ≤ Y ∧ e*Y ≤ B⁻¹ ∧ ¬ Fits u l e Y δ := by
    by_contra! bad
    exact h (eventually_atTop.2 ⟨max 1 M,fun b hb e Y he hY hB => bad b hb e Y he hY hB⟩)
  choose B hB e Y he hY hb hf using get
  have hx (M) := (le_max_left _ _).trans (hB M)
  have hy (M) := (hx M).trans (hY M)
  have ht : Tendsto B atTop atTop :=
    tendsto_atTop_mono (fun M => (le_max_right _ _).trans (hB M)) tendsto_id
  have hi := (tendsto_inv_atTop_zero.comp ht)
  have he' : Tendsto e atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hi he (fun i => (le_mul_of_one_le_right (he i) (hy i)).trans (hb i))
  have hp : Tendsto (fun i => e i * Y i) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
      (fun i => mul_nonneg (he i) (zero_le_one.trans (hy i))) hb
  exact (eventually_fits u l r hd he' hp (tendsto_atTop_mono hY ht)).exists.elim
    (fun i h => hf i h)

end Active

end ErdosWoods.Comparison.Orders.Radicals
