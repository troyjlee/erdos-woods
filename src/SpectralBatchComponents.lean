import SelectedArchiveRedundant
import SpectralInterleavedCost

/-!
# The tapped and marked portions of a projected packet slate
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
open ErdosWoods.Comparison.Four.Spectral (Size)
open Real Finset NumberField Module
open OAI.NumberTheory.Beal Cone Sweep
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] {M : Mesh ι} {K : Type} [Field K] [NumberField K]
    {s : Shape} {k : ℕ} {A : Pattern K s k ι}
    {α : Type} [Fintype α] [DecidableEq α] {P : Nat.Primes}
    {symbol : α → Fin (k+1)} {penalty : α → ℝ} {H B : ℝ}

variable {n c h : ℕ} {a : Fin n} {pick : Fin n → Fin c}
    {row : Fin n → α} {d : Fin c}

namespace Instructions
variable (D : Instructions M A P symbol penalty H B n c)
    (h : ℕ) (p : Fin n) (b : Fin c) (F : Face M A P symbol penalty H B)
variable {w z : ℝ} {ℓ : ℕ}

open Schedule OAI.NumberTheory.Transcendence.Arith
variable {q : ℕ} {δ : ℝ} (V : Palette q M A δ)
    {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))

open OAI.NumberTheory.Beal.Cone WindowPrice ProbeCalculus Discount Filter
open Sweep.Bands
variable {η : ℝ} {I : Sector} {dir : Direction η s I}
    {m : Type} [Fintype m]

open Polar
open Filtration (Column)
variable {R χ : Type} [Fintype R] [DecidableEq R] {κ : ℝ} {v : FinPlace K}
   {L : ScaledModel v κ} {W : World L.series} {cut : Cut}

variable {β γ : Type} [Fintype β] [Fintype γ] {N : β → ℕ}
    [DecidableEq (γ ⊕ Column N)]
    (σ : Gal(K/ℚ)) (Y : γ → Column N → 𝓞 K)
    (t₀ : β → ℝ) (u : ℝ)
    (X Z : PacketBatch K m dir χ (slices p α × (γ ⊕ Column N)))
    (T : PanelTime K s χ) (z : ℝ) (ℓ : ℕ)
    {U : Type} [Fintype U] [Nonempty U] {E : Env U}
    {f : U → X.Space} (hf : E.Local X.env f)

omit [DecidableEq α] [Fintype U] [Nonempty U] [DecidableEq (γ ⊕ Column N)] in
theorem fixed_pull :
    ((X.prefixBill ℓ T.prefixDepth + X.fixed T).pull hf).Taps := by
  have h : (X.prefixBill ℓ T.prefixDepth + X.fixed T).Taps := by
    rw [Test.Taps,Test.all_add]
    refine ⟨?_,X.fixed_taps T⟩
    simp [PacketBatch.prefixBill,Circuit.frontTap]
  generalize X.prefixBill ℓ T.prefixDepth + X.fixed T = U₁ at *
  induction U₁ using Test.induct2 <;> simp_all [Test.Taps]

omit [DecidableEq α] [Fintype U] [Nonempty U] [DecidableEq (γ ⊕ Column N)] in
theorem marker_pull :
    ((X.terminal T T.markerDepth).pull hf).Pure :=
  pure_pull _ (marks_pure _ _ _)

omit [DecidableEq α] [Fintype U] [Nonempty U] [DecidableEq (γ ⊕ Column N)] in
theorem components :
    (X.prefixBill ℓ T.prefixDepth + X.fixed T).pull hf +
      (X.terminal T T.markerDepth).pull hf = (X.prior T ℓ).pull hf := by
  rw [←map_add,X.prior_eq]
  unfold PacketBatch.terminal PacketBatch.prefixBill
  congr 1
  ac_rfl

#print axioms fixed_pull
#print axioms components

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
