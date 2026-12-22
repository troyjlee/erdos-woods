import SelectedArchiveEarn
import SpectralBatchMachines

/-! # Verifying the switched experiment on two concrete packet batches -/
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


variable [DecidableEq γ] [DecidableEq β]

theorem priced_revenue (L : ScaledModel v κ) :
    (revenue (D.projectedMachine p σ Y t₀ u X T z ℓ hf)).read L =
      ((D.prime p X T z ℓ).pull hf).read L := by
  exact pull_archive (fun a k i => (D.signal_typed p X.typed a k i).comp hf)
    σ Y (D.initial p z) t₀ u ℓ T.prefixDepth (fixed_pull p X T ℓ hf)
    (marker_pull p X T hf) L (D.signal_typed p X.typed) hf (fun _ _ _ => rfl)
    (X.prior T ℓ) (D.retained p (fun a k i => (D.signal_typed p X.typed a k i).comp hf) σ Y
      (D.initial p z) t₀ u (fixed_pull p X T ℓ hf)
      (marker_pull p X T hf) X hf (fun _ _ _ _ => rfl) T ℓ (components p X T ℓ hf) L)
    (congrArg (Test.read L) (components p X T ℓ hf))

theorem trial_paired (L : ScaledModel v κ) :
    Paired L (D.leftMachine p σ Y t₀ u X Z T z ℓ) (D.rightMachine p σ Y t₀ u X Z T z ℓ)
      (D.sumMachine p σ Y t₀ u X Z T z ℓ) := by
  refine ⟨⟨_,D.priced_revenue p σ Y t₀ u X T z ℓ Env.local_fst L⟩,
    ⟨_,D.priced_revenue p σ Y t₀ u Z T z ℓ Env.local_snd L⟩,
    ⟨I,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro a x y
  apply Prod.ext
  · funext i
    simp only [sumMachine,leftMachine,rightMachine,projectedMachine,machine,packed,Polar.decode,
      Pi.add_apply,Prod.fst_add,fromLeft,fromRight,Function.comp_apply,smul_add,mul_add,Finset.sum_add_distrib]
    ring
  · funext i
    simp only [sumMachine,leftMachine,rightMachine,projectedMachine,machine,packed,Polar.decode,
      Pi.add_apply,Prod.snd_add,fromLeft,fromRight,Function.comp_apply,smul_add]

#print axioms trial_paired
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
