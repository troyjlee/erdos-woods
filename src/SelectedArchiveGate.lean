import SelectedArchiveSignal
import SpectralMachinePrior

/-! # The rotated graph is a reversible integral change at every tap -/
set_option autoImplicit false
set_option maxHeartbeats 700000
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
variable {κ : ℝ} {v : FinPlace K} {L : ScaledModel v κ}
    {W : World L.series} {c : Cut} {ℓ : ℕ} {w : ℝ}
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.WindowPrice

lemma gate_rotate {x : W.Val (fun _ => 𝓞 K)} (h : W.HasTapMod c w ℓ x) :
    W.HasTapMod c w ℓ (fun i ω => σ • x i ω) := by
  exact h.map fun _ =>
    (MulSemiringAction.toRingEquiv (Gal(K/ℚ)) (𝓞 K) σ).toRingHom.toAddMonoidHom

variable (y : W.Val (fun _ => γ ⊕ Column N → 𝓞 K))

omit [Fintype γ] in
theorem gate_accepts (h : ∀ j, W.HasTapMod c w ℓ (fun i ω => y i ω j)) :
    Jet.accepts W c w ℓ (fun i ω => decode σ Y (y i ω)) := by
  refine ⟨fun j => ?_,fun j => gate_rotate σ⁻¹ (h (.inr j))⟩
  exact (gate_rotate σ⁻¹ (h (.inl j))).sub
    (World.hasTapMod_pointwise_sum (s:=univ) (x:=fun r i ω => Y j r * (σ⁻¹ • y i ω (.inr r)))
      fun r _ => (gate_rotate σ⁻¹ (h (.inr r))).mul_left _)


omit [Fintype γ] in
theorem gate_iff : Jet.accepts W c w ℓ (fun i ω => decode σ Y (y i ω)) ↔
    ∀ j, W.HasTapMod c w ℓ (fun i ω => y i ω j) := by
  refine ⟨fun h => ?_,gate_accepts σ Y y⟩
  have he : ∀ j, W.HasTapMod c w ℓ (fun i ω => σ⁻¹ • y i ω j) := by
    rintro (j|r)
    · have a := (h.1 j).add
        (World.hasTapMod_pointwise_sum (s:=univ)
          (x:=fun r i ω => Y j r * (σ⁻¹ • y i ω (.inr r)))
          fun r _ => (h.2 r).mul_left (Y j r))
      convert a using 1
      funext i ω
      simp [decode]
    · exact h.2 r
  intro j
  simpa only [smul_inv_smul] using gate_rotate σ (he j)

#print axioms gate_iff
end ErdosWoods.Comparison.Orders.Tree.Polar
