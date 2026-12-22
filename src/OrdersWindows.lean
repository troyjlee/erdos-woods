import OAI.NumberTheory.Beal.WindowPrice.Existence
import OAI.NumberTheory.Beal.WindowPrice.Recession
import OAI.NumberTheory.Beal.Cone
import OAI.NumberTheory.Beal.Bose.Existence
import OAI.NumberTheory.Beal.Gauss.Existence
import OAI.NumberTheory.Beal.Profile.Existence
import OAI.NumberTheory.Beal.Degree.Penalty
import OAI.NumberTheory.Beal.Sensor.Main
import OAI.NumberTheory.Beal.JetBounds.LocalJets
open NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Transcendence.Arith

/-!
A raw comparison for simultaneous probes. The type of the markers is
`Test K A`, with no restriction to a single frequency band or a single order.
The two inequalities in `Window.Readings` are local inequalities in actual
scaled labs. The proof transfers them to the common pricing system and
uses its product formula, once for the source and once for the archive.
-/
set_option autoImplicit false

noncomputable section
namespace ErdosWoods.Comparison.Orders

theorem pricing_exists (K : Type) [Field K] [NumberField K] :
    Nonempty (WindowPrice.System K) := by
  have := Cone.costs
  have := bose
  have := univBose
  have := profiles
  have := Degree.penaltyTheory
  exact WindowPrice.from_inputs Gauss.existence WindowPrice.sensorFormula K

variable {K : Type} [Field K] [NumberField K]

structure Window {X : Type} (K : Type) [Field K] [NumberField K] (A : Env X) where
  places : Finset (FinPlace K)
  κ : ℝ
  pos : 0 < κ
  markers : Test K A
  taps : FinPlace K → Test K A
  archive : Test K A
  enlarged : Test K A
  depth : FinPlace K → ℝ
  range (v) : depth v ∈ Set.Icc (0 : ℝ) 1
  taps_pure (v) : (taps v).Pure
  archive_pure : archive.Pure
  enlarged_pure : enlarged.Pure

namespace Window

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable (b : Window K A)

def shallow (v : FinPlace K) := (b.markers.scale (b.depth v))

/-- Local tests may depend on the place. The `cap` is net of the local
kernel savings. The `gain` is net of the cost of any idle rows. -/
structure Readings (source : FinPlace K → Test K A) (cap gain : FinPlace K → ℝ) : Prop where
  near (v) : v ∈ b.places → ∀ L : ScaledModel v b.κ, L.testPrice.cost (b.shallow v) ≤ cap v
  exchange (v) : v ∈ b.places → ∀ L : ScaledModel v b.κ,
    L.testPrice.cost (source v) + L.testPrice.cost b.enlarged + gain v ≤
      L.testPrice.cost (b.taps v + b.markers) + L.testPrice.cost b.archive

/-- The local left side after eliminating the warm readings. -/
def net (C : TestPrice K) (cold cap gain : FinPlace K → ℝ) (v : FinPlace K) :=
    cold v + C.cost b.enlarged + gain v - C.cost b.archive - cap v -
      (1 - b.depth v) * C.cost (b.taps v + b.markers) - b.depth v * C.cost (b.taps v)

/-- This version permits replacing the source by a different system of
warm probes, as in neutral substitution. -/
theorem compare_local (P : WindowPrice.System K)
    (source : FinPlace K → Test K A) (cold cap gain : FinPlace K → ℝ)
    (h : b.Readings source cap gain) (v) (hv : v ∈ b.places) :
    b.net P.C cold cap gain v ≤
      (cold v - (P.W v b.κ).cost (source v)) +
        (P.C.cost b.enlarged - (P.W v b.κ).cost b.enlarged) := by
  have := Cone.costs
  have := bose
  have := profiles
  have h₁ : (P.W v b.κ).cost (b.shallow v) ≤ cap v :=
    (P.W_transfer v b.pos).le (.cost _) (.const _) (h.near v hv)
  have h₂ : (P.W v b.κ).cost (source v) + (P.W v b.κ).cost b.enlarged + gain v ≤
      (P.W v b.κ).cost (b.taps v + b.markers) + (P.W v b.κ).cost b.archive :=
    (P.W_transfer v b.pos).le (.add (.add (.cost _) (.cost _)) (.const _))
      (.add (.cost _) (.cost _)) (h.exchange v hv)
  have h₃ := P.dom v b.pos b.archive_pure
  have h₄ := P.recession_add v b.pos (b.range v) (b.taps_pure v) b.markers
  unfold shallow at h₁
  unfold net
  linarith only [h₁, h₂, h₃, h₄]

theorem compare (P : WindowPrice.System K)
    (source : FinPlace K → Test K A) (cold cap gain : FinPlace K → ℝ) (cost : ℝ)
    (h : b.Readings source cap gain)
    (hs : ∑ v ∈ b.places, v.place.weight * (cold v - (P.W v b.κ).cost (source v)) ≤ cost) :
    ∑ v ∈ b.places, v.place.weight * b.net P.C cold cap gain v ≤
      cost + b.κ * b.enlarged.fee := by
  refine le_trans (Finset.sum_le_sum fun v hv =>
    mul_le_mul_of_nonneg_left (b.compare_local P source cold cap gain h v hv)
      v.place.weight_pos.le) ?_
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_le_add hs (P.pf_pure b.pos b.places b.enlarged_pure)

/-- Comparison for an exact source. No product formula or price inequalities
are required as input, only the two local lab estimates. -/
theorem compare_exact (P : WindowPrice.System K) (source : Test K A)
    (cap gain : FinPlace K → ℝ) (hc : source.Covered b.places)
    (h : b.Readings (fun _ => source) cap gain) :
    ∑ v ∈ b.places, v.place.weight * b.net P.C (fun _ => P.C.cost source) cap gain v ≤
      P.C.cost (source.discount b.κ) - P.C.cost source +
        b.κ * (source.fee + b.enlarged.fee) := by
  rw [mul_add, ← add_assoc]
  exact b.compare P _ _ _ _ _ h (P.pf b.pos hc)

#print axioms pricing_exists
#print axioms compare_exact
end Window
end ErdosWoods.Comparison.Orders
