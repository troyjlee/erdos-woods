import SelectedArchiveProposal
import SelectedArchiveServe

/-! # Read any emitted coordinate through the reversible prefix transform -/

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



theorem delivery_lift {i : ℕ} {τ : Gal(K/ℚ)} {B : Band} {d : ℝ}
    {X₀ Z₀ : Type} [Finite X₀] [Finite Z₀] [Nonempty X₀] [Nonempty Z₀]
    {A₀ : Env X₀} {A₁ : Env Z₀} {f : Z₀ → X₀} {x : X₀ → 𝓞 K}
    (hl : A₁.Local A₀ f) {S : Test K A₀} {S' : Test K A₁}
    (he : S.pull hl ≤ S') (hx : x ∈ deliveries S I κ τ B i d) :
    x ∘ f ∈ deliveries S' I κ τ B i d := by
  obtain ⟨R,rfl⟩ := exists_add_of_le he
  apply delivery_left
  intro v u hu hu' L W w hw P b F hr
  change deliversOn S I κ τ B i d x at hx
  rw [←Test.pull_scale,Test.read_pull,World.sees_comap (.of_forall fun _ => hl)] at hw
  exact hx v u hu hu' L W _ hw.2 F hr

theorem left_retains :
    (X.prior T ℓ).pull (Env.local_fst (B:=Z.env)) ≤
    revenue (D.leftMachine p σ Y t₀ u X Z T z ℓ) := by
  rw [revenue,priorTest,←components p X T ℓ Env.local_fst]
  exact le_trans le_self_add le_add_self

theorem coordinate {i : γ} {τ : Gal(K/ℚ)} {B : Band} {d' : ℝ} {order : ℕ}
    (j : slices p α × m)
    (h : ∀ a, σ⁻¹ • (X.circuits (a,.inl i)).out j.2 ∈
      deliveries (X.prior T ℓ) I κ τ B order d') :
    (D.leftMachine p σ Y t₀ u X Z T z ℓ).original Y j i ∈
      deliveries (revenue (D.leftMachine p σ Y t₀ u X Z T z ℓ)) I κ τ B order d' := by
  rw [leftMachine,projectedMachine,machine_original]
  have eq :
      (fun x : X.Space × Z.Space => σ⁻¹ • D.signal p X.waves j.1 j.2 (.inl i) x.1) =
      ∑ a, (σ⁻¹ • D.context p j.1 a) •
        ((σ⁻¹ • (X.circuits (a,.inl i)).out j.2) ∘ Prod.fst) := by
    funext x
    simp only [signal_apply,Finset.smul_sum,Finset.sum_apply,Pi.smul_apply,Function.comp_apply,
      smul_mul',smul_eq_mul]
    rfl

  simp only [Function.comp_apply]
  rw [eq]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
    (delivery_lift Env.local_fst (D.left_retains p σ Y t₀ u X Z T z ℓ) (h a))

#print axioms coordinate
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
