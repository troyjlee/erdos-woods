import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Set.Finite.Basic

/-! # Independent statements for the meanscale three-term bound -/

set_option autoImplicit false
namespace MeanScaleReference
open Real

def radical : Prop :=
  ∀ N : ℕ, 2 ≤ N → ((9:ℕ):ℝ)/((16:ℕ):ℝ) * ((2:ℕ):ℝ)^221683 ≤ log N →
    N^2501 < ((N^3-N).primeFactors.prod id)^2500

def inclusion : Prop :=
  ∀ x y : ℕ, x < y → (∀ i < 3, (y+i).primeFactors ⊆ (x+i).primeFactors) →
    log (y+1:ℕ) < ((9:ℕ):ℝ)/((16:ℕ):ℝ) * ((2:ℕ):ℝ)^221683

def counterexample : Prop :=
  ∀ x y : ℕ, x < y → (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) →
    log (y+1:ℕ) < ((9:ℕ):ℝ)/((16:ℕ):ℝ) * ((2:ℕ):ℝ)^221683 ∧
      ((y+1:ℕ):ℝ) < exp (((9:ℕ):ℝ)/((16:ℕ):ℝ) * ((2:ℕ):ℝ)^221683)

def centres : Prop :=
  ∀ M N : ℕ, 2 ≤ M → M < N →
    (∀ i < 3, (N-1+i).primeFactors ⊆ (M-1+i).primeFactors) →
    log N < ((9:ℕ):ℝ)/((16:ℕ):ℝ) * ((2:ℕ):ℝ)^221683

def natural : Prop :=
  ∀ x y : ℕ, x < y → (∀ i < 3, (y+i).primeFactors ⊆ (x+i).primeFactors) →
    y+1 < 2^(2^221683)

def finite : Prop :=
  {u : ℕ × ℕ | u.1 < u.2 ∧ ∀ i < 3, (u.2+i).primeFactors ⊆ (u.1+i).primeFactors}.Finite

end MeanScaleReference
