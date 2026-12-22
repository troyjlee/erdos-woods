import SelectedArchiveOne

/-! # A reusable finite budget for the portal, independent of the later frequencies -/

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

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {W : World L.series}

variable {Z : Type} [Fintype Z] [Nonempty Z] {R : Env Z}
  {M₀ M₁ M₂ : Machine K (A.prod R) (α × m) γ N}
  {F : ∀ j, Discount.Flag K (Symmetric.Rows (N j))}
  {B : Matrix (Column N) (Column N) (𝓞 K)}


open Jets
variable {P : Prism v.resPrime K} {Ω J : Type} {R₀ : Jet.Panels (v:=v) P Ω}
  (U : Jet.Channels R₀ γ J) [LinearOrder J] [LinearOrder β]

/-- All thresholds needed before the prefix depth may be sent to infinity.
    The number of bits and the finite sets of slots do not depend on the
    arithmetic modulus, on the scale of the probe, or on the ambient box. -/
structure Report (Y : γ → Column N → 𝓞 K)
    (B : Matrix (Column N) (Column N) (𝓞 K)) (d : Column N → ℝ)
    (gain : ℝ) (w : ℕ) where
  price : ℝ
  digits : ℕ
  precision : ℕ
  shifts : ℕ
  slots : Ω → Finset (Jets.Slot v.resPrime K)
  value : Ω → ℝ
  pos : 0 ≤ price
  below : ∀ k, 0 ≤ d k
  bound : ∀ k, d k ≤ price
  estimate : gain ≤ ∑ a ∈ R₀.parts, (R₀.band a).width * (value a - U.fee a)
  expense : ∀ a ∈ R₀.parts, ∀ i,
    Jet.contacts P (U.depth a i) (U.index a i) U.slot ≤ (R₀.band a).lo * price
  fine : U.Reads (fun _ => price) digits
  enclosed : U.Enclosed slots
  covers : ∀ {b : Budget v.resPrime}, shifts ≤ b.shifts → precision ≤ b.n → U.Covers b

  fits : ∀ q : ℕ, [NeZero q] → ∀ {t : ℝ}, price + w*Real.log q ≤ t →
    U.Fits (q:𝓞 K) (fun _ => price) (fun _ => t)
  triangle : ∀ {b : Budget v.resPrime}, shifts ≤ b.shifts → precision ≤ b.n →
    ∀ a ∈ R₀.parts, (R₀.band a).hi * price ≤ b.energy →
    U.Triangulated Y B d b a price (value a) (slots a)

end ErdosWoods.Comparison.Orders.Tree.Polar
