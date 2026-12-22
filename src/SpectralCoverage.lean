import SpectralBundle

/-!
# Simultaneous coverage of all finite height and trace terms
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


structure Covered (r : Radicals (Row.ratio y j).value E) (A : Layout s) (t : A.Piece → ℕ)
    (H N : ℕ) (S : Finset ℕ) : Prop where
  subset : Prices.primes s y ⊆ S
  primes : Prices.Covers s S
  trace : Trace.Covers S H N
  height : (∑ i, r.markHeight s i) = r.archCost s +
    (∑ v ∈ points E S, v.place.weight * r.finitePart v s)
  det : totalOn A (fun x => t x.2 * Settings.detTerm r A x) =
    ∑ v ∈ points E S, v.place.weight * r.detTotal v A t

omit [IsGalois ℚ E] in
theorem cover_grid (H N : ℕ) :
    ∀ᶠ B : Finset ℕ in atTop, r.Covered A t H N (B.filter Nat.Prime) := by
  filter_upwards [eventually_ge_atTop (Prices.primes s y),eventually_ge_atTop (range (H*N+1)),
    r.height_truncate s,totalOn.det A r t] with B hs ht hh hd
  have hpr : ∀ p ∈ B.filter Nat.Prime, Nat.Prime p := fun _ h => (mem_filter.mp h).2
  have hb : Prices.primes s y ⊆ B.filter Nat.Prime :=
    fun p h => mem_filter.mpr ⟨hs h,Prices.prime s y p h⟩
  have h := Prices.covers s y
  have hp : points E (B.filter Nat.Prime) = points E B := by
    ext v
    simp only [mem_points,mem_filter,and_iff_left v.resPrime.property]
  refine ⟨hb,⟨hpr,hb h.two,hb h.three,fun w hw => hb (h.powers w hw)⟩,
    ⟨hpr,fun p pr hl => mem_filter.mpr
      ⟨ht (mem_range.mpr (Nat.lt_succ_of_le hl)), pr⟩⟩,?_,?_⟩
  · rwa [hp]
  rwa [hp]

theorem price_le (h : r.Covered A t H N B) {ε : ℝ}
    (hu : r.gridVolume A t n B L H N f ≤
      r.gridFlag n B + r.gridHeight A t n - boardCorrection A t E n +
      boardBase A t E n + r.gridTarget A t n + localDifferent E B / 2 *
        r.gridSquare n s L H N f + ε) :
    r.priceScale n * r.gap s B ≤
      traceScale E n * A.gridCharge t L H N f B + boardLoss A t E n + ε := by
  have h₁ := sub_le_iff_le_add'.mpr hu
  rw [r.grid_balance A t n h.primes h.height h.det] at h₁
  linarith only [h₁]

#print axioms cover_grid
#print axioms price_le
end ErdosWoods.Comparison.Orders.Radicals
