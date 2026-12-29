import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Set.Finite.Basic

/-! # Independent statements for the meanscale three-term bound -/

set_option autoImplicit false
namespace MeanScaleReference
open Real

def radical : Prop :=
  ∀ N : ℕ, 2 ≤ N → ((5:ℕ):ℝ)/((13:ℕ):ℝ) * ((2:ℕ):ℝ)^215455 ≤ log N →
    N^2501 < ((N^3-N).primeFactors.prod id)^2500

def inclusion : Prop :=
  ∀ x y : ℕ, x < y → (∀ i < 3, (y+i).primeFactors ⊆ (x+i).primeFactors) →
    log (y+1:ℕ) < ((5:ℕ):ℝ)/((13:ℕ):ℝ) * ((2:ℕ):ℝ)^215455

def counterexample : Prop :=
  ∀ x y : ℕ, x < y → (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    log (y+1:ℕ) < ((5:ℕ):ℝ)/((13:ℕ):ℝ) * ((2:ℕ):ℝ)^215455 ∧
      ((y+1:ℕ):ℝ) < exp (((5:ℕ):ℝ)/((13:ℕ):ℝ) * ((2:ℕ):ℝ)^215455)

def centres : Prop :=
  ∀ M N : ℕ, 2 ≤ M → M < N →
    (∀ i < 3, (N-1+i).primeFactors ⊆ (M-1+i).primeFactors) →
    log N < ((5:ℕ):ℝ)/((13:ℕ):ℝ) * ((2:ℕ):ℝ)^215455

def natural : Prop :=
  ∀ x y : ℕ, x < y → (∀ i < 3, (y+i).primeFactors ⊆ (x+i).primeFactors) →
    y+1 < 2^(2^215455)

/-- An independent numerical check with the fine tolerance written out. -/
def certificate_floor : Prop :=
  ∀ {L t : ℝ} {E : ℕ}, 0 < L → 0 < t →
    (((3675:ℕ):ℝ) / ((1000:ℕ):ℝ) * (L * (((708:ℕ):ℝ) / ((100:ℕ):ℝ) / t ^ 3)) /
      (((6780:ℕ):ℝ) / ((10000:ℕ):ℝ) * L *
        (((243680635133333379457647964395377541757526136077262938112:ℕ):ℝ) / ((2:ℕ):ℝ) ^ 4532))) ^ 2 ≤
      (((243680635133333379457647964395377541757526136077262938112:ℕ):ℝ) /
        ((2:ℕ):ℝ) ^ 4532) / ((3:ℕ):ℝ) →
    t^99 * (((4:ℕ):ℝ) * ((10:ℕ):ℝ)^30 * ((300000:ℕ):ℝ)^5) ≤
      ((4:ℕ):ℝ) / ((3:ℕ):ℝ) * ((2:ℕ):ℝ)^E → 215455 ≤ E

def finite : Prop :=
  {u : ℕ × ℕ | u.1 < u.2 ∧ ∀ i < 3, (u.2+i).primeFactors ⊆ (u.1+i).primeFactors}.Finite

/-- The interval check combines the separate lower and upper proofs. -/
def ordered_interval : Prop :=
  ∀ {x y : ℕ}, x < y → (∀ i < 3, (y+i).primeFactors ⊆ (x+i).primeFactors) →
    0 < x ∧ 2^56 < y ∧
      log (y+1:ℕ) < ((5:ℕ):ℝ)/((13:ℕ):ℝ) * ((2:ℕ):ℝ)^215455 ∧
      y+1 < 2^(2^215455)

def ordered_interval_iff : Prop :=
  (∀ x y : ℕ, (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) → x = y) ↔
    ∀ x y : ℕ, 0 < x → x < y → 2^56 < y → y+1 < 2^(2^215455) →
      ¬ (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)

end MeanScaleReference
