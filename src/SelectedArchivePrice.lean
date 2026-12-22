import SelectedArchiveReceipt

/-! # Simultaneous estimate for all selected trials -/
set_option maxHeartbeats 4500000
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
local notation "𝓕" => (P.ready_funds W R D i b₁ V₀ β₀ A₀ x hh Λ hm σ l T)
local notation "ϖ" => (Trial.weight Gal(E/ℚ) (Fin c) (Fin (G^40)) μ₀)
local notation "𝓛" => (P.launch W R D i b₁ V₀ β₀ A₀ x hh Λ hm σ l T)
local notation "𝒰" => (P.trials W R D i V₀ β₀ A₀ x hh Λ hm T)
local notation "Ω₀" => (P.trials_factor W R D i V₀ β₀ A₀ x hh Λ hm T)

open scoped BigOperators
attribute [local instance] Trial.finite Trial.nonempty Trial.blocks Trial.cells

theorem trials_paid [Nonempty P.Alphabet] [NeZero c] :
    (1-θ) * P.history R (D.elapsed i V₀ β₀) +
      (𝔼 l, log (Tuning.positions (modulusBase S) G l)) * P.inputMass ≤
      Trial.avg univ 𝒰 Trial.paid := by
  have : NeZero G := ⟨by exact_mod_cast (show (0:ℝ) < G from (by norm_num : (0:ℝ) < 2).trans_le
    T.ready.scale).ne'⟩
  exact P.avg_paid R D i V₀ β₀ hh Λ hm _ 𝒰 Ω₀ W.pr (fun l => P.prefix_positive W l)
    (positions_subset W.pr) T.zero T.one
    (fun b => P.clean_places W R D i b V₀ hh Λ hm T) T.market
    (fun σ b l => P.launch_charge W R D i b V₀ β₀ A₀ x hh Λ hm σ l T)

theorem trials_overlap [Nonempty P.Alphabet] [NeZero c] :
    Trial.avg univ 𝒰 (fun t => t.reserve.common) =
      P.totalWindfall W.t₀ S W.Z₀ W.H₀ w := by
  have : NeZero G := ⟨by exact_mod_cast (show (0:ℝ) < G from (by norm_num : (0:ℝ) < 2).trans_le
    T.ready.scale).ne'⟩
  exact avg_overlap 𝒰 Ω₀ _ (fun j => P.launch_overlap W R D i j.2.1 V₀ β₀ A₀ x hh Λ hm
    j.1 j.2.2 T)

#print axioms trials_paid
#print axioms trials_overlap
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
