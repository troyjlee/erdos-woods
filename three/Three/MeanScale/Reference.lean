import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Set.Finite.Basic

/-! # Independent statements for the meanscale three-term bound -/

set_option autoImplicit false
namespace MeanScaleReference
open Real

def radical : Prop :=
  ∀ N : ℕ, 2 ≤ N → ((9:ℕ):ℝ)/((16:ℕ):ℝ) * ((2:ℕ):ℝ)^218748 ≤ log N →
    N^2501 < ((N^3-N).primeFactors.prod id)^2500

def inclusion : Prop :=
  ∀ x y : ℕ, x < y → (∀ i < 3, (y+i).primeFactors ⊆ (x+i).primeFactors) →
    log (y+1:ℕ) < ((9:ℕ):ℝ)/((16:ℕ):ℝ) * ((2:ℕ):ℝ)^218748

def counterexample : Prop :=
  ∀ x y : ℕ, x < y → (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    log (y+1:ℕ) < ((9:ℕ):ℝ)/((16:ℕ):ℝ) * ((2:ℕ):ℝ)^218748 ∧
      ((y+1:ℕ):ℝ) < exp (((9:ℕ):ℝ)/((16:ℕ):ℝ) * ((2:ℕ):ℝ)^218748)

def centres : Prop :=
  ∀ M N : ℕ, 2 ≤ M → M < N →
    (∀ i < 3, (N-1+i).primeFactors ⊆ (M-1+i).primeFactors) →
    log N < ((9:ℕ):ℝ)/((16:ℕ):ℝ) * ((2:ℕ):ℝ)^218748

def natural : Prop :=
  ∀ x y : ℕ, x < y → (∀ i < 3, (y+i).primeFactors ⊆ (x+i).primeFactors) →
    y+1 < 2^(2^218748)

def finite : Prop :=
  {u : ℕ × ℕ | u.1 < u.2 ∧ ∀ i < 3, (u.2+i).primeFactors ⊆ (u.1+i).primeFactors}.Finite

/-- The interval check combines the separate lower and upper proofs. -/
def ordered_interval : Prop :=
  ∀ {x y : ℕ}, x < y → (∀ i < 3, (y+i).primeFactors ⊆ (x+i).primeFactors) →
    0 < x ∧ 2^56 < y ∧
      log (y+1:ℕ) < ((9:ℕ):ℝ)/((16:ℕ):ℝ) * ((2:ℕ):ℝ)^218748 ∧
      y+1 < 2^(2^218748)

def ordered_interval_iff : Prop :=
  (∀ x y : ℕ, (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) → x = y) ↔
    ∀ x y : ℕ, 0 < x → x < y → 2^56 < y → y+1 < 2^(2^218748) →
      ¬ (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)

end MeanScaleReference
