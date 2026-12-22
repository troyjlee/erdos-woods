import SpectralMachineOriginal

/-!
# Translate graph coefficients while preserving all literal tests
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
  {R : Type} [Fintype R] {xa : α → m → R → X → 𝓞 K}
  (hx : ∀ a k i, A.Typed I (xa a k i))
  (σ : Gal(K/ℚ)) (W : Matrix R R (𝓞 K)) (d : α → ℝ) (h : R → ℝ)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

def turned (xa : α → m → R → X → 𝓞 K) (a : α) (k : m) (i : R) (x : X) :=
  σ⁻¹ • xa a k i x

omit [Fintype X] [Nonempty X] [Fintype α] [Fintype m] [Fintype R] in
include hx in
theorem turned_typed (a : α) (k : m) (i : R) :
    A.Typed I (turned σ xa a k i) := (hx a k i).post (σ⁻¹ • ·)

omit [Fintype X] [Nonempty X] [Fintype α] [Fintype m] in
theorem applyRows_turn (a : α) (k : m) (i : R) :
    applyRows W (turned σ xa a k) i =
      fun x => σ⁻¹ • (applyRows (σ • W) (xa a k) i x) := by
  funext x
  simp [applyRows,turned,Finset.sum_apply,Finset.smul_sum,smul_eq_mul,smul_mul']

theorem rotated_posts :
    (posts (fun a k => applyRows_typed (turned_typed hx σ a k) W) d h).read L =
    (posts (fun a k => applyRows_typed (hx a k) (σ • W)) d h).read L := by
  simp only [read_posts,applyRows_turn,see_automorphism]

#print axioms rotated_posts

end ErdosWoods.Comparison.Orders.Tree.Polar
