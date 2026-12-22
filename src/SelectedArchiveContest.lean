import SelectedArchiveMatch
import SelectedArchiveValue

/-! # Conditions for all trials at the chosen sweep position -/
set_option maxHeartbeats 1500000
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

structure Contest (G : ℕ) (z u₀ θ η : ℝ) : Prop where
  ready : P.Mature W R G
  graph : P.Mature W R ⌊u₀⌋₊
  wide : ⌊u₀⌋₊ ≤ G
  price : ∀ a, 0 ≤ D.initial i z a ∧ D.initial i z a + u₀ ≤ (G:ℝ)^110
  pitch : Pitch η
  spread : 2*R.shape.height*η ≤ ε
  log_bound : ∀ l, log (Tuning.positions (modulusBase S) G l) ≤ (G:ℝ)^45
  zero : 0 ≤ θ
  one : θ ≤ 1
  market : ∀ b, Liquid i b V₀ hh Λ hm θ
  clean : ∀ b v, v ∈ distant i b V₀ hh Λ → v.abv (discr E) = 1 ∧ v ∉ points E S

variable (T : P.Contest W R D i V₀ hh Λ hm G z u₀ θ η)

omit [Profiles] in
include T in
theorem clean_places : Disjoint (points E S) (distant i b₁ V₀ hh Λ) :=
  disjoint_left.mpr fun v hv h => (T.clean b₁ v h).2 hv


omit [Profiles] in
include T in
theorem prior_range (v : FinPlace E) :
    priorScale i b₁ V₀ hh Λ S G v ∈ Set.Ioc (0:ℝ) 1 := by
  have h₁ := (show (1:ℝ) ≤ 2 by norm_num).trans T.ready.scale
  exact Tuning.priorDepth_range (by exact_mod_cast h₁) T.ready.max _ _ _

omit [Profiles] in
include W in
theorem prefix_positive : 0 < Tuning.positions (modulusBase S) G l :=
  pow_pos (modulus_positive W.pr) _

omit [Profiles] in
include T in
theorem time_coverage : 3^R.shape.height * Tuning.span G ≤ Tuning.time G := by
  have hG := (show (1:ℝ) ≤ 2 by norm_num).trans T.ready.scale
  refine (mul_le_mul_of_nonneg_right T.ready.cover (by unfold Tuning.span; positivity)).trans ?_
  unfold Tuning.span Tuning.time
  rw [←pow_succ']
  exact pow_le_pow_right₀ hG (by decide)

#print axioms clean_places
#print axioms prior_range
#print axioms prefix_positive
#print axioms time_coverage
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
