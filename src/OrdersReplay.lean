import OrdersNeutral
import OrdersTransfer

/-!
# Local realization interface

This module gives a sufficient, finite-test interface for constructing
filtered comparisons. A `Quote` can be generated only from local lab
inequalities for real marker tests, addition and nonnegative scaling.
One may, for example, take different probe sets in each member of a
finite average. The numerical hypothesis in `Bundle.Realized` is the
warm lower estimate and the cold calibration with their common term
made explicit. No price or spectral inequality is installed as an axiom.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders
open Finset NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open Cone NeutralSubstitution Filter OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

inductive Quote (P : WindowPrice.System K) : ℝ → ℝ → Prop
  | source {X : Type} [Finite X] [Nonempty X] {A : Env X}
      (b : Window K A) (T : Test K A) (cap gain : FinPlace K → ℝ)
      (covered : T.Covered b.places) (lab : b.Readings (fun _ => T) cap gain) :
      Quote P (∑ v ∈ b.places, v.place.weight *
          b.net P.C (fun _ => P.C.cost T) cap gain v)
        (P.C.cost (T.discount b.κ) - P.C.cost T + b.κ * (T.fee + b.enlarged.fee))
  | neutral [IsGalois ℚ K]
      {X J : Type} [Finite X] [Nonempty X] [Fintype J] {A : Env X}
      (b : Window K A) (s : Spectral.Input K) (Y : Signals K A J) (T : Test K A)
      (large : Y.Large s) (pure : T.Pure) {δ : ℝ} (gap : 0 < δ)
      (supply : ∀ᶠ v in cofinite, Supply s Y T b.pos δ v)
      (S H : Finset (FinPlace K)) (support : ∀ v, (s.flag v).w ≠ 0 → v ∈ S)
      (disj : Disjoint S H) (places : b.places = S ∪ H) (cap gain : FinPlace K → ℝ)
      (lab : b.Readings (fun v => T + if v ∈ S then Y.flagTaps (s.flag v) else Y.taps 0)
        cap gain) :
      Quote P (∑ v ∈ b.places, v.place.weight * b.net P.C
        (fun _ => P.C.cost (T + Y.taps 0)) cap gain v)
        (P.C.cost (T + Y.taps s.band.width) - P.C.cost (T + Y.taps 0) +
          b.κ * (T.fee + b.enlarged.fee))
  | add {x y z w : ℝ} (q : Quote P x y) (r : Quote P z w) :
      Quote P (x+z) (y+w)
  | scale {x y : ℝ} (t : ℝ) (ht : 0 ≤ t) (q : Quote P x y) : Quote P (t*x) (t*y)

theorem Quote.le {P : WindowPrice.System K} {x y : ℝ} (q : Quote P x y) : x ≤ y := by
  induction q with
  | source b T cap gain covered lab => exact b.compare_exact P T cap gain covered lab
  | neutral b s Y T large pure gap supply S H support disj places cap gain lab =>
      exact b.compare_neutral P s Y T large pure gap supply S H support disj places cap gain lab
  | add _ _ i j => exact add_le_add i j
  | scale _ ht _ i => exact mul_le_mul_of_nonneg_left i ht

namespace Bundle
variable {I U : Type*} (b : Bundle I U)

def warmDeduction := b.flag + b.det + ∑ i ∈ b.packets, (b.order i).contact

def coldCharge := b.base - b.correction + (∑ h ∈ b.scalars, (b.scalar h).product) +
    b.frame + ∑ i ∈ b.packets, (b.leaves i - (b.order i).product)

theorem cost_split : b.rhs = b.warmDeduction + b.coldCharge := by
  simp only [rhs, warmDeduction, coldCharge, sum_add_distrib, sum_sub_distrib]
  ring

def Realized (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ P : WindowPrice.System K, ∀ ε : ℝ, 0 < ε →
    ∃ warm cold base : ℝ, Quote P warm cold ∧
      base + b.lhs - b.warmDeduction ≤ warm + ε ∧
      cold ≤ base + b.coldCharge + ε

theorem comparison (h : b.Realized K) : b.lhs ≤ b.rhs := by
  obtain ⟨P⟩ := pricing_exists K
  by_contra! h'
  obtain ⟨w, c, d, hq, hl, hr⟩ := h P ((b.lhs - b.rhs) / 3) (by linarith)
  linarith only [hq.le, hl, hr, b.cost_split, h']

end Bundle

/-- All algebraic records for an approximation of specified accuracy.
The degree of the pricing field, the absolute degree, and the order n
are allowed to grow as ε decreases. -/
structure Approximation {V : Type*} (s : Columns V) (ε : ℝ) where
  I : Type
  U : Type
  G : Type
  [finite : Fintype G]
  K : Type
  [field : Field K]
  [number : NumberField K]
  n : ℕ
  hn : 0 < n
  l : Lifts G
  a : Absolute V
  change : ∀ v ∈ s.places, a.Change s l v
  b : Bundle I U
  conserved : b.Conserved
  t : Profile
  mean : t.energy 0 ≤ ε
  data : SymmetricData s a l n t b
  small : b.error ≤ ε * Fintype.card G * Symmetric.J n
  realized : b.Realized K

theorem bound_of_approximations {V : Type*} {s : Columns V}
    (h : ∀ ε : ℝ, 0 < ε → Nonempty (Approximation s ε)) : s.totals.Bound := by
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
  have := r.data.small r.change r.hn r.conserved (r.b.comparison r.realized) _ hp r.mean r.small
  linarith

#print axioms Quote.le
#print axioms Bundle.comparison
#print axioms bound_of_approximations
end ErdosWoods.Comparison.Orders
