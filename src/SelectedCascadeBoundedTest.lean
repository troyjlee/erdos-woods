import SelectedCascadeCapacity
/-! Uniform bounds for the finitely many Hermite coefficients in each zoom experiment. -/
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


variable [Algebra.IsAlgebraic ℚ F] [Finite X] [Fintype J] [Fintype D]
open Hermite

def Enclosed (r : Port P n → ℝ) (m : Δ → ℝ) (h : ℕ) : Prop :=
  ∀ (k : Powers P n) (x : P.Assign n) (τ : F →+* ℂ) (z : Port P n → ℂ),
    (∀ i, ‖z i‖ = r i) → ∃ M, Covers M h ∧
      Fits m n (A₀.input e u τ z x) (A₀.twist τ z) (counts Δ k) M

theorem enclosed (r : Port P n → ℝ) (m : Δ → ℝ) :
    ∀ᶠ h in atTop, A₀.Enclosed e u r m h := by
  refine eventually_all.mpr fun k => eventually_all.mpr fun x => ?_
  obtain ⟨M,hM⟩ := A₀.capacity e u r x m (counts Δ k)
  filter_upwards [covers M] with h hc
  exact fun τ z hz => ⟨M,hc,hM τ z hz⟩

#print axioms enclosed
end Bank
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
