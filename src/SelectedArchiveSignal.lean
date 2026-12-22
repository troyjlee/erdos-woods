import SpectralRecoverBoth
import OrdersMachine

/-! # Decoding the graph differences on a rotated alphabet -/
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

def decode (x : γ ⊕ Column N → 𝓞 K) : Jet.Inputs K γ (Column N) :=
  (fun i => σ⁻¹ • x (.inl i) - ∑ j, Y i j * (σ⁻¹ • x (.inr j)),
   fun j => σ⁻¹ • x (.inr j))

def packed (xa : α → m → (γ ⊕ Column N) → X → 𝓞 K)
    (i : α × m) (x : X) :=
  decode σ Y (fun a => xa i.1 i.2 a x)

include hx in
omit [Fintype α] [Fintype m] [Fintype X] [Nonempty X] [Fintype γ] in
lemma packed_typed (i : α × m) : A.Typed I (packed σ Y xa i) := by
  intro x y hxy
  exact congrArg (decode σ Y) (funext fun j => hx i.1 i.2 j hxy)

variable (d : α → ℝ) (t : β → ℝ) (u : ℝ) (ℓ : ℕ) (w : ℝ)
    {base old : Test K A} (hbase : base.Taps) (hold : old.Pure)

def machine : Machine K A (α × m) γ N where
  cut := .full I
  signal := packed σ Y xa
  typed := packed_typed hx σ Y
  d := fun i => d i.1
  t := t
  U := u
  modulus := ℓ
  prefixDepth := w
  fixed := base
  old := old
  basic := hbase
  pure := hold

#print axioms machine
end ErdosWoods.Comparison.Orders.Tree.Polar
