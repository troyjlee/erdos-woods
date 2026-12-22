module

public import Grid.Comparison.FourLog

/-!
# From consecutive certified intervals to separation

The schedule begins just beyond the elementary interval at level 3.
Its last entry has zero truncation weights and covers every larger start.
The analytic estimates and the finite enumerations remain separate inputs.
-/

@[expose] public noncomputable section
namespace ErdosWoods.Comparison.Four

structure Band where
  g : ℕ
  limit : ℕ
  price : Profile
  cert : LogCertificate

namespace Band
def next (b : Band) := b.limit^b.g - 2

/-- Closed upper endpoint for a finite interval. Level zero denotes the tail. -/
def InRange (b : Band) (y : ℕ) : Prop := b.g = 0 ∨ y ≤ b.limit^b.g - 3

def depth (b : Band) := if b.g = 0 then 1 else b.g - 1

/-- All numerical inequalities needed for the reduction are decidable. -/
def valid (k : ℕ) : ℕ → List Band → Bool
  | _, [] => false
  | L, b :: bs =>
    decide (7 ≤ L ∧ b.price.Cleared k b.cert.m ∧ b.cert.Accepted L) &&
    if b.g = 0 then
      bs.isEmpty && decide (b.price.outer = 0 ∧ b.price.inner = 0)
    else
      decide (3 ≤ b.g) && valid k b.next bs

/-- The weighted estimates from the analytic argument. -/
def Estimates : ℕ → List Band → Prop
  | _, [] => True
  | L, b :: bs =>
    (∀ y, L ≤ y → b.InRange y → b.price.Estimate b.depth y) ∧ Estimates b.next bs

/-- The finite search is only required on the bounded intervals. -/
def Covered : ℕ → List Band → Prop
  | _, [] => True
  | L, b :: bs =>
    (b.g ≠ 0 → SearchCovered b.g b.limit L) ∧ Covered b.next bs

theorem passes {k L y : ℕ} {bs : List Band} (hk : 26 ≤ k) (ok : valid k L bs = true)
    (analytic : Estimates L bs) (search : Covered L bs) (lo : L ≤ y) :
    PassesAt k y := by
  induction bs generalizing L with
  | nil => simp [valid] at ok
  | cons b bs ih =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨hl, fee, cert⟩, rest⟩ := ok
    have hL : 0 < L := by omega
    have good := Profile.good_of_certificate fee cert hL
    rw [Estimates] at analytic
    rw [Covered] at search
    split at rest <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at rest
    · rename_i tail
      obtain ⟨_, hout, hin⟩ := rest
      have peak : b.price.peak = 0 := by simp [Profile.peak, hout, hin]
      exact (analytic.1 y lo (.inl tail)).passes hL good lo (.inr peak)
    · rename_i finite
      rcases le_or_gt y (b.limit^b.g - 3) with hi | gt
      · have h := analytic.1 y lo (.inr hi)
        simp only [depth, finite, ↓reduceIte] at h
        exact Profile.passes_of_search hk rest.1 hl lo hi good h (search.1 finite)
      · exact ih rest.2 analytic.2 search.2 (by unfold next; omega)

end Band

/-- Join the elementary first interval to the schedule of weighted estimates. -/
theorem passes_from_bands {k N : ℕ} {bs : List Band} (hk : 26 ≤ k)
    (ok : Band.valid k (N^3-2) bs = true)
    (analytic : Band.Estimates (N^3-2) bs)
    (first : SearchCovered 3 N 7)
    (search : Band.Covered (N^3-2) bs) {y : ℕ} (hy : 0 < y) : PassesAt k y := by
  rcases le_or_gt y (N^3-3) with hi | large
  · exact (passes_of_first_search first hy hi).mono hk
  · exact Band.passes hk ok analytic search (by omega)

theorem separates_of_powers {k : ℕ} (h : ∀ y, 0 < y → PassesAt k y) : Separates 4 := by
  apply separates_of_rad_bound
  intro y hy
  simpa [Finset.prod_range_succ, blockRad] using (h y hy).lt_rad.le

end ErdosWoods.Comparison.Four
