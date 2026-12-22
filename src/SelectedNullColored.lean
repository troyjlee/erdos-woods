import SelectedNullStrands

/-!
# Resolving the measured interaction by valuation gap

For the same level the list interaction is half the ordered sum. Every
positive gap contributes a single ordered sum from higher to lower.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith.Local (norm_p_lt_one)
open scoped Classical
open Descent Real
open ErdosWoods.Comparison.Orders.Symmetric (contact)
open Null (Mode)
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] {t : ℚ}

open OAI.NumberTheory.Transcendence.Arith
open Selected Discount
variable [IsGalois ℚ E] (r : Radicals t E) (v : FinPlace E) (P : Prism v.resPrime E)
open ErdosWoods.Comparison.Four.Spectral (Size)
open ErdosWoods.Comparison.Orders.Symmetric (cross interaction prior)
variable {s : Size} (A : Layout s) (w : Bool → A.Piece → ℕ)


def link (a b : A.Piece → ℝ) (p : Nat.Primes) (e : ℕ) (u : ℝ) (i : ℕ) :=
  A.step a ((p.val:ℝ)^(i+e)*u) * A.step b ((p.val:ℝ)^i*u) / (p.val:ℝ)^(i+e)

def readingPair (a b : A.Piece → ℝ) (p : Nat.Primes) (e : ℕ) (u : ℝ) :=
  ∑ i ∈ range A.last, link A a b p e u i

def reading (k : Mode) (p : Nat.Primes) (e : ℕ) (u : ℝ) :=
  readingPair A (stripe A w k) (stripe A w k) p e u

theorem colored_same (hh : Homogeneous P) (u : ℝ) (i : ℕ) :
    interaction P (r.coloredBatch v A w u i) = Fintype.card Gal(E/ℚ) *
      (different v.resPrime E / 2 *
        link A (stripe A w .principal) (stripe A w .principal) v.resPrime 0 u i +
        (different v.resPrime E - quarterDiff v.resPrime) / 2 *
        link A (stripe A w .twisted) (stripe A w .twisted) v.resPrime 0 u i) := by
  rw [interaction,r.colored_cross,r.level_same v P _ _ _ hh]
  simp only [stripe_step,link,Nat.add_zero]
  ring

theorem colored_higher (u : ℝ) (i e : ℕ) :
    cross P (r.coloredBatch v A w u (i+(e+1))) (r.coloredBatch v A w u i) =
      Fintype.card Gal(E/ℚ) * log v.resPrime.val *
        (link A (stripe A w .principal) (stripe A w .principal) v.resPrime (e+1) u i +
          Mode.twisted.char (v.resPrime.val^(e+1)) *
          link A (stripe A w .twisted) (stripe A w .twisted) v.resPrime (e+1) u i) := by
  rw [r.colored_cross,r.level_earlier v P _ _ _ (e+1) (Nat.succ_pos _)]
  simp only [stripe_step,link]

theorem strands_value (hh : Homogeneous P) {u : ℝ} (hu : 1 ≤ u) :
    interaction P (enumerate v A (r.strands A w) u) = Fintype.card Gal(E/ℚ) *
      ((different v.resPrime E / 2 * reading A w .principal v.resPrime 0 u +
        (different v.resPrime E - quarterDiff v.resPrime) / 2 *
          reading A w .twisted v.resPrime 0 u) +
        log v.resPrime.val * (∑ e ∈ range A.last,
          (reading A w .principal v.resPrime (e+1) u +
            Mode.twisted.char (v.resPrime.val^(e+1)) * reading A w .twisted v.resPrime (e+1) u))) := by
  rw [interaction_perm P (r.strands_perm v A w hu),
    Haar.interaction_batches _ _ _ (r.colored_nil v A w hu),mul_add,← mul_assoc]
  simp only [r.colored_same v P A w hh,r.colored_higher,reading,readingPair,
    mul_sum,← sum_add_distrib]

#print axioms strands_value
end ErdosWoods.Comparison.Orders.Radicals
