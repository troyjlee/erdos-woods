module

public import Grid.Comparison.FourFilter
public import Grid.Comparison.FourPercentTables

/-!
# The intervals starting at level five

The first two finite intervals end at 25729⁴ - 3. On every subsequent
bounded interval the external enumeration reported no hits. This file
isolates exactly what those empty rows would imply and omits the first
two intervals from both the search and the analytic assumptions.
-/

@[expose] public noncomputable section
namespace ErdosWoods.Comparison.Four

namespace Band

/-- Use the 64-bit filter when the prime limit fits. The maximum permits
the general theorem to apply to arbitrary larger limits as well. -/
def hits (L : ℕ) (b : Band) : Finset ℕ :=
  rowStarts (max (2^64-1) (b.limit^2)) b.g b.limit L

theorem hits_empty_iff {L : ℕ} {b : Band} (hg : 3 ≤ b.g) (lo : 7 ≤ L) :
    hits L b = ∅ ↔ ∀ y, L ≤ y → y ≤ b.limit^b.g-3 → D (b.g-1) y ≤ y := by
  have mem (y : ℕ) : y ∈ hits L b ↔
      L ≤ y ∧ y ≤ b.limit^b.g-3 ∧ y < D (b.g-1) y :=
    mem_rowStarts_iff hg (le_max_right _ _) lo
  constructor
  · intro h y hL hi
    by_contra! bad
    have hy := (mem y).mpr ⟨hL, hi, bad⟩
    rw [h] at hy
    exact Finset.notMem_empty _ hy
  · intro h
    ext y
    simp only [mem, Finset.notMem_empty, iff_false]
    exact fun ⟨hL,hi,bad⟩ => bad.not_ge (h y hL hi)

/-- The unbounded row has no finite search. -/
def EmptyRows : ℕ → List Band → Prop
  | _, [] => True
  | L, b :: bs => (b.g ≠ 0 → hits L b = ∅) ∧ EmptyRows b.next bs

theorem coverage_of_empty {k L : ℕ} {bs : List Band} (ok : valid k L bs = true)
    (h : EmptyRows L bs) : Covered L bs := by
  induction bs generalizing L with
  | nil => trivial
  | cons b bs ih =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [EmptyRows] at h
    rw [Covered]
    have rest := ok.2
    split at rest
    · rename_i last
      cases bs with
      | nil => exact ⟨fun n => (n last).elim, trivial⟩
      | cons => simp at rest
    · rw [Bool.and_eq_true, decide_eq_true_eq] at rest
      refine ⟨fun finite => ?_, ih rest.2 h.2⟩
      apply (searchCovered_iff_subset rest.1
        (le_max_right (2^64-1) (b.limit^2))).mpr
      change hits L b ⊆ _
      rw [h.1 finite]
      exact Finset.empty_subset _

end Band

namespace Percent
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def later := bands.tail
def laterTables := tables.tail

theorem later_valid : Band.valid 100 (25729^4-2) later = true := by decide +kernel
theorem later_checked : Band.checked later laterTables = true := by decide +kernel

/-- Thirty-eight bounded intervals and one unbounded interval. -/
theorem later_layout : later.length = 39 ∧ (later.filter (·.g != 0)).length = 38 ∧
    later.all (fun b => decide ((b.g = 0 ∨ 5 ≤ b.g) ∧ b.limit^2 ≤ 2^64-1)) = true := by
  decide +kernel

def LaterWeighted : Prop := Band.Weighted (25729^4-2) later laterTables
def LaterSearch : Prop := Band.Covered (25729^4-2) later
def NoHits : Prop := Band.EmptyRows (25729^4-2) later

theorem NoHits.covered (h : NoHits) : LaterSearch :=
  Band.coverage_of_empty later_valid h

theorem passes_later (h : LaterWeighted) (c : LaterSearch)
    {y : ℕ} (lo : 25729^4-2 ≤ y) : PassesAt 100 y :=
  Band.passes (by decide) later_valid
    (Band.estimates_of_weighted h later_checked later_valid) c lo

#print axioms passes_later
#print axioms NoHits.covered
end Percent
end ErdosWoods.Comparison.Four
