import SelectedArchiveCredit
import SelectedArchiveReclaim

/-! # Funding both sides of a trial -/
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 4096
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

variable {S : Finset ℕ} {w : ℕ} {ε₀ : ℝ}
open ErdosWoods.Comparison.Orders.Tree Tree.Archive Tree.Tiling.Palette.Instructions
variable (W : P.ReadyAt S w L H N f ε₀)
  {a b : ℝ} (R : V.Split r F S (fun v => (r.paired v).Q)
    (fun v => F.refineAt (Row.ratio y j) v w) a b)
  {G : ℕ}

open Tree.Tiling Tree.Tiling.Palette Tree.Polar
open Cone WindowPrice Tree.Schedule Sweep Sweep.Bands
variable {p₀ : Nat.Primes} {D' B e : ℝ} {n₀ c : ℕ}
    (D : Instructions F.mesh (P.rotated R) p₀ P.translated (P.reserveFee D') e B n₀ c)
    (i : Fin n₀) (b₁ : Fin c)
    {q : ℕ} {δ : ℝ} (V₀ : Palette q F.mesh (P.rotated R) δ)
    {d₀ : Type} [Fintype d₀] (β₀ : Module.Basis d₀ ℤ (𝓞 E))
    {η : ℝ} {I : Sector} {dir : Direction η R.shape I}
    {m₀ : Type} [Fintype m₀] [Nonempty m₀]
    (A₀ : Method β₀ m₀ R.shape) (x : (Fin n₀ → P.Alphabet) → Source E m₀ dir)
    {ε U g : ℝ} (hh : 0 ≤ ε)
    (Λ : V₀.Display n₀ c U g)
    {m' : ℕ} (hm : 0 < m') {z u₀ θ : ℝ}
    (σ : Gal(E/ℚ)) (l : Fin (G^40))
    [Profiles]
variable (T : P.Contest W R D i V₀ hh Λ hm G z u₀ θ η)

local notation "ℓ₀" => (Tuning.positions (modulusBase S) G l)
local notation "a₀" => (D.batch i b₁ V₀ β₀ A₀ x (P.mainLetter σ))
local notation "a₁" => (D.batch i b₁ V₀ β₀ A₀ x (P.reserveLetter σ))
local notation "κ₀" => (exp (Λ.cand i b₁))
local notation "hκ" => (exp_pos (Λ.cand i b₁))
local notation "τ₀" => (times V₀ hh Λ (Tuning.time G) (Tuning.high G) (Tuning.span G))
local notation "ν₀" => (zero_le_one.trans (tol_scale w))
local notation "M₀" => (D.leftMachine i σ W.Z₀.Y W.t₀ u₀ a₀ a₁ τ₀ z ℓ₀)
local notation "M₁" => (D.rightMachine i σ W.Z₀.Y W.t₀ u₀ a₀ a₁ τ₀ z ℓ₀)
local notation "M₂" => (D.sumMachine i σ W.Z₀.Y W.t₀ u₀ a₀ a₁ τ₀ z ℓ₀)
local notation "𝒫" => (P.clean_places W R D i b₁ V₀ hh Λ hm T)
local notation "𝕋" => (P.time_coverage W R D i V₀ hh Λ hm T)
local notation "d₀₀" => (priorScale i b₁ V₀ hh Λ S G)
local notation "Δ₀" => (Tuning.extension (modulusBase S) G)
set_option quotPrecheck false
local notation "A₁" => (D.awardAt i b₁ V₀ β₀ hh Λ (P.fullAllocation R) σ S (fun v => (r.paired v).Q) (fun v => F.refineAt (Row.ratio y j) v w) hm ℓ₀)
local notation "f₀" => (P.localFlags ν₀)
local notation "g₀" => (fun v => P.windfallAt W.Z₀ W.H₀ v (r.paired v) (F.refineAt (Row.ratio y j) v w) W.t₀ (1 + Haar.tol w))
local notation "μ₀" => (Selection.measure i m₀ I P.Alphabet)
local notation "η₁" => (P.prior_range W R D i b₁ V₀ hh Λ hm T)
local notation "𝓗" => (P.cast_stock W R D i b₁ V₀ β₀ A₀ x hh Λ hm σ l T)
local notation "𝓒" => (P.venue W R D i b₁ V₀ β₀ A₀ x hh Λ hm σ l T)
local notation "𝓡" => (D.proposal i σ W.Z₀.Y W.t₀ u₀ a₀ a₁ τ₀ z ℓ₀ 𝓒 f₀ d₀₀ A₁ g₀ (fun v => (η₁ v).1) (fun v => (η₁ v).2) rfl (fun _ => rfl))

theorem ready_funds : Funded M₀ M₁ M₂ Δ₀ 𝓒 𝓡 :=
  D.funded i σ W.Z₀.Y W.t₀ u₀ a₀ a₁ τ₀ z ℓ₀ 𝓒 f₀ d₀₀ A₁ g₀
    (fun v => (η₁ v).1) (fun v => (η₁ v).2)
    rfl (fun _ => rfl) Δ₀
    (P.ready_prior W R D i b₁ V₀ β₀ A₀ x hh Λ hm σ l T)
    (P.ready_portal W R D i b₁ V₀ β₀ A₀ x hh Λ hm σ l T)

#print axioms ready_funds
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
