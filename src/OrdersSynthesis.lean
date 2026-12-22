import OrdersAverages
import OrdersTransfer

/-!
# Synthesis from local measurements and cold calibration

Each permissible experiment has concrete finite alphabets, independent
integer orders, integral marks, actual jet supply and scaled-model price
inequalities. The comparison here uses the same pricing system in all
experiments and permits errors in the individual estimates after taking
finite weighted averages.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open Finset NumberField Discount Discount.Trial
open scoped Classical

attribute [local instance] Trial.finite Trial.nonempty Trial.blocks Trial.cells
variable {K : Type} [Field K] [NumberField K] {I U V : Type*}

structure Calibration (b : Bundle I U) (C : TestPrice K) (δ : ℝ) where
  Λ : Type
  levels : Finset Λ
  run : Λ → Trial K
  /-- Mass times mean log-width, before subtracting prefixes. -/
  width : ℝ
  /-- Old-band, leaf-contact, and prefix terms. -/
  prefixes : ℝ
  /-- Sum of pivot deductions in the pure tap test. -/
  deductions : ℝ
  /-- Increase of the graph widths when realizing an arbitrary metric. -/
  scaling : ℝ
  prior : avg levels run (fun X => X.prior C) ≤ δ
  extension : avg levels run (fun X => X.reserve.growth C) ≤ δ
  discount : avg levels run (fun X => X.pure C) ≤
    -width + scaling + b.base - b.correction + (∑ h ∈ b.scalars, (b.scalar h).product) + δ
  mixed : avg levels run (fun X => X.reserve.increment C) ≤ deductions + b.flag + δ
  markers : avg levels run (fun X => X.reserve.payment) ≤
    width + prefixes + (∑ i ∈ b.packets, b.leaves i) + δ
  saving : prefixes ≤ avg levels run paid + δ
  portal : b.lhs + deductions + scaling - b.det - b.frame +
      (∑ i ∈ b.packets, (b.order i).product) - (∑ i ∈ b.packets, (b.order i).contact) ≤
    avg levels run (fun X => X.reserve.common) + δ

theorem Calibration.filtered [IsGalois ℚ K] {b : Bundle I U} {P : WindowPrice.System K} {δ : ℝ}
    (R : Calibration b P.C δ) : b.lhs ≤ b.rhs + 7 * δ := by
  have h := Trial.average R.levels R.run P
  unfold Bundle.rhs
  simp only [sum_add_distrib,sum_sub_distrib]
  linarith only [h, R.prior, R.extension, R.discount, R.mixed, R.markers, R.saving, R.portal]

def Bundle.Calibrated (b : Bundle I U) (K : Type) [Field K] [NumberField K] :=
  ∀ P : WindowPrice.System K, ∀ δ : ℝ, 0 < δ → Nonempty (Calibration b P.C δ)

theorem Bundle.Calibrated.filtered [IsGalois ℚ K] {b : Bundle I U} (h : b.Calibrated K) :
    b.lhs ≤ b.rhs := by
  obtain ⟨P⟩ := pricing_exists K
  by_contra! hh
  obtain ⟨R⟩ := h P ((b.lhs-b.rhs)/8) (by linarith)
  linarith only [R.filtered,hh]

/-- The mean profile and dispersion costs can depend on ε. The internal
calibrations may subsequently be made as accurate as necessary. -/
structure Certificate (s : Columns V) (ε : ℝ) where
  I : Type
  U : Type
  G : Type
  [finite : Fintype G]
  K : Type
  [field : Field K]
  [number : NumberField K]
  [galois : IsGalois ℚ K]
  n : ℕ
  hn : 0 < n
  l : Lifts G
  a : Absolute V
  change : ∀ v ∈ s.places, a.Change s l v
  b : Bundle I U
  conserved : b.Conserved
  t : Orders.Profile
  mean : t.energy 0 ≤ ε
  data : SymmetricData s a l n t b
  small : b.error ≤ ε * Fintype.card G * Symmetric.J n
  prices : b.Calibrated K

theorem bound_of_certificates {s : Columns V}
    (h : ∀ ε : ℝ, 0 < ε → Nonempty (Certificate s ε)) : s.totals.Bound := by
  suffices s.excess ≤ 0 by
    unfold Columns.excess at this
    unfold Totals.Bound
    linarith
  by_contra! pos
  have hp : 0 < s.excess / 15 := by positivity
  obtain ⟨r⟩ := h _ hp
  let := r.finite
  let := r.field
  let := r.number
  let := r.galois
  have := r.data.small r.change r.hn r.conserved r.prices.filtered _ hp r.mean r.small
  linarith

#print axioms Calibration.filtered
#print axioms bound_of_certificates
end ErdosWoods.Comparison.Orders
