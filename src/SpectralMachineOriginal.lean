import SelectedArchiveSignal
import SpectralTranslatedMatrix

/-!
# Recover an original signal from the translated graph differences
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus
open NumberField OAI.NumberTheory.Transcendence.Arith Filter Finset
open scoped Classical
open Sweep Discount WindowPrice
open Filtration (Column)
open ErdosWoods.Comparison.Orders.Metric
variable {K : Type} [Field K] [NumberField K] {I : Sector}
  {α m : Type} [Fintype α] [Fintype m]
  {β γ : Type} [Fintype β] [Fintype γ] {N : β → ℕ}
  {X : Type} [Fintype X] [Nonempty X] {A : Env X}
  {xa : α → m → (γ ⊕ Column N) → X → 𝓞 K}
  (hx : ∀ a k i, A.Typed I (xa a k i))
  (σ : Gal(K/ℚ)) (Y : γ → Column N → 𝓞 K)

variable (d : α → ℝ) (t : β → ℝ) (u : ℝ) (ℓ : ℕ) (w : ℝ)
    {base old : Test K A} (hbase : base.Taps) (hold : old.Pure)

variable {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

omit [Fintype X] [Nonempty X] [Fintype α] [Fintype m] [Fintype γ] in
theorem machine_original (i : α × m) (j : γ) :
    (machine hx σ Y d t u ℓ w hbase hold).original Y i j =
      fun x => σ⁻¹ • xa i.1 i.2 (.inl j) x := by
  funext x
  simp [Machine.original,Jet.joined,machine,packed,decode]

omit [Fintype α] [Fintype m] [Fintype γ] [Fintype β] in
theorem see_automorphism (g : X → 𝓞 K) (r : ℝ) :
    see L.series A r (fun x => σ • g x) = see L.series A r g := by
  apply le_antisymm
  · exact visible_map (fun z : 𝓞 K => σ • z) (mem_visible.mpr le_rfl)
  · have h : (fun x => σ⁻¹ • σ • g x) ∈
        visible (𝓞 K) (see L.series A r (fun x => σ • g x)) r :=
      visible_map (fun z : 𝓞 K => σ⁻¹ • z) (mem_visible.mpr le_rfl)
    simpa only [inv_smul_smul,mem_visible] using h

#print axioms machine_original
#print axioms see_automorphism

end ErdosWoods.Comparison.Orders.Tree.Polar
