import SpectralTally

/-!
# Terms of the filtered comparison for one symmetric block
-/

set_option autoImplicit false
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
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E) {s : Size} (A : Layout s)
  (t : A.Piece → ℕ) (n : ℕ)
open ErdosWoods.Comparison.Orders.Symmetric (J rank)
open Filtration Filtration.Clip
open Filter
open scoped Topology
variable {L H N m K d Z C : ℕ} {f : ℕ → ℝ} {B : Finset ℕ}


def priceScale := J n * r.lifts.degree

def traceScale (E : Type) [Field E] [NumberField E] (n : ℕ) :=
  Symmetric.rank n * (n:ℝ)^2 * Fintype.card Gal(E/ℚ)

theorem priceScale_pos (hn : 0 < n) : 0 < r.priceScale n :=
  mul_pos (Symmetric.J_pos hn) (Nat.cast_pos.mpr r.lifts.pos)

theorem traceScale_bound : traceScale E n ≤ 12 * r.priceScale n := by
  have he : (Fintype.card Gal(E/ℚ):ℝ) = r.lifts.degree * (2:ℝ) := by
    simpa using r.lifts.sum (fun _ => 1)
  rw [priceScale,traceScale,he]
  linarith only [mul_le_mul_of_nonneg_right (Symmetric.J_bound n)
    (Nat.cast_nonneg r.lifts.degree : (0:ℝ) ≤ _)]

def gridVolume (B : Finset ℕ) (L H N : ℕ) (f : ℕ → ℝ) :=
  r.gridExactSum A t n B L H N f - Symmetric.rank n * (n:ℝ)^2 *
    gridShift (E:=E) (y:=y) (j:=j) B L H N f

def gridSquare (s : Size) (L H N : ℕ) (f : ℕ → ℝ) :=
  r.priceScale n / 2 * squareMass s + traceScale E n * Null.squares L H N f

def gridFlag (B : Finset ℕ) := r.priceScale n * r.flagsPaid B

def gridTarget := r.priceScale n * Infinity.total s + traceScale E n * A.arch t

def boardBase (E : Type) [Field E] [NumberField E] (n : ℕ) :=
  traceScale E n * (A.logarithmic (fun I => (t I:ℝ)) * A.average (fun I => (t I:ℝ)))

def boardCorrection (E : Type) [Field E] [NumberField E] (n : ℕ) :=
  (n:ℝ) * gram n * (Fintype.card Gal(E/ℚ) * A.average (fun I => (t I:ℝ)))

def boardLoss (E : Type) [Field E] [NumberField E] (n : ℕ) :=
  (n:ℝ) * Symmetric.rank n * (Fintype.card Gal(E/ℚ) * A.average (fun I => (t I:ℝ)))

def gridHeight :=
  r.priceScale n * r.archCost s +
    (n:ℝ) * (gram n + Symmetric.rank n) *
      (Fintype.card Gal(E/ℚ) * A.average (fun I => (t I:ℝ))) +
    Symmetric.rank n * (n:ℝ)^2 * totalOn A (fun x => t x.2 * Settings.detTerm r A x)

theorem grid_balance (b : Prices.Covers s B)
    (hb : (∑ i, r.markHeight s i) = r.archCost s +
      (∑ v ∈ points E B, v.place.weight * r.finitePart v s))
    (hd : totalOn A (fun x => t x.2 * Settings.detTerm r A x) =
      ∑ v ∈ points E B, v.place.weight * r.detTotal v A t) :
    r.gridVolume A t n B L H N f -
      (r.gridFlag n B + r.gridHeight A t n - boardCorrection A t E n +
       boardBase A t E n + r.gridTarget A t n + localDifferent E B / 2 * r.gridSquare n s L H N f) =
    r.priceScale n * r.gap s B - traceScale E n * A.gridCharge t L H N f B -
      boardLoss A t E n := by
  have ha : r.gridExactSum A t n B L H N f =
      J n * (∑ v ∈ points E B, v.place.weight * r.primaryLimit v s) +
      Symmetric.rank n * (n:ℝ)^2 *
        (∑ v ∈ points E B, v.place.weight * r.gridTraceLimit v A t L H N f) := by
    rw [gridExactSum,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun v _ => by unfold gridLimitAt; ring
  rw [gridVolume,ha,r.primary_sum b hb,r.grid_trace_sum A t b.only hd]
  unfold gridFlag gridHeight boardCorrection boardBase gridTarget gridSquare
    Layout.gridCharge boardLoss priceScale traceScale
  ring

#print axioms grid_balance
end ErdosWoods.Comparison.Orders.Radicals
