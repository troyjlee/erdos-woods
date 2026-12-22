import SelectedArchiveContest

/-! # Current marker preparation and full benchmark -/
set_option maxHeartbeats 1800000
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

omit [Profiles] [Nonempty m₀] in
include T in
theorem cast_stock : P.stocked W.Z₀ M₀ hκ :=
  P.actual_stock R D i b₁ V₀ β₀ A₀ x hh Λ σ W.Z₀ W.t₀ _ _ _ u₀ z ℓ₀
    T.pitch T.spread (by unfold Tuning.span; positivity) 𝕋

local notation "𝓗" => (P.cast_stock W R D i b₁ V₀ β₀ A₀ x hh Λ hm σ l T)

def venue :=
  P.table W R M₀ hκ T.ready rfl rfl
    (fun i => (T.graph.stage i).trans (Nat.floor_le (Nat.pos_of_floor_pos (Nat.cast_pos.mp ((by norm_num : (0:ℝ) < 2).trans_le T.graph.scale))).le)) (fun a => T.price a.1)
    𝓗 (distant i b₁ V₀ hh Λ) 𝒫

local notation "𝓒" => (P.venue W R D i b₁ V₀ β₀ A₀ x hh Λ hm σ l T)
local notation "f₀" => (P.localFlags ν₀)


omit [Profiles] [Nonempty m₀] in
theorem venue_flag (v : FinPlace E) :
    (𝓒).flagged v = inspect M₀ (f₀ v) := rfl

#print axioms venue
#print axioms venue_flag
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
