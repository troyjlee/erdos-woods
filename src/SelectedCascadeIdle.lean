import SelectedCascadeSpin
/-! Independent signs retain the one-coordinate charge for the ordinary part. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Gauss PowerPrice Sensor ProbeCalculus Profile Filter Topology
namespace Carriers
open Jacobi.Trail Ledger

variable {K F X D J : Type} [Field K] [NumberField K] [Field F] [CharZero F]
  [IsAlgClosed F] {A : Env X} {N : ℕ} (P : Mux K A J D N) (e : K →+* F)
  {b : ℝ} {Δ : Finset D}

variable {P e} {v : FinPlace K} {n : ℕ}
open MvPolynomial
namespace Bank
variable (A₀ : Bank P Δ v) (e : K →+* F) {R R' : Type} [CommRing R] [CommRing R']
  (u : Gal(K/ℚ)) (f : F →+* R) (z : Port P n → R)

variable [Finite X] [Nonempty X] [Fintype J] [Fintype D]
  (τ : F →+* ℂ) (w : Port P n → ℂ) {α : ℝ}
open Hermite

variable {q : ℕ} {ζ : F} (hz : IsPrimitiveRoot ζ q) (hq : 0 < q)


variable {g : D → ℝ}

omit [Nonempty X] in
theorem idle_mean
    (hs : ∀ d ∉ Δ, ∀ t, ‖sig (w ∘ some) d t‖ = exp (α + P.radius (τ.comp e) d t))
    (hg : ∀ d, ∑ t, exp (2 * P.radius (τ.comp e) d t) *
      (𝔼 x, ‖τ (P.coefficient e true n d t x)‖ ^ 2) ≤ g d) (i : Fin q) :
    (𝔼 η : Signs P, 𝔼 x, idleCost e τ (rotate hz hq Δ τ w (i,η)) Δ α x) ≤
      n * ∑ d ∈ Δᶜ, P.weight d / 2 * g d := by
  simp only [idleCost,expect_sum_comm,←mul_expect]
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  have h' := mem_compl.mp hd
  rw [expect_comm]
  simp_rw [sign_mean e hz hq Δ τ w i d h',expect_sum_comm,norm_mul,hs d h',mul_pow,←mul_expect]

  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hg d) (div_pos (P.weight_pos d)
      (show (0:ℝ) < 2 by norm_num)).le) (Nat.cast_nonneg n))
  rw [mul_sum,mul_sum,mul_sum]
  refine le_of_eq (sum_congr rfl fun t _ => ?_)
  rw [←exp_nat_mul,show ((2:ℕ):ℝ) = 2 by norm_num,mul_add,exp_add,
    neg_mul,exp_neg]
  field_simp

#print axioms idle_mean
end Bank
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
