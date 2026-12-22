import SelectedCascadeFurnish
import SelectedCascadeStandard
/-! One truncation of the quadratic series works for every torus point and every conjugate. -/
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


omit [IsAlgClosed F] in
theorem bounded {I : Type} [Algebra.IsAlgebraic ℚ F]
    (r : I → ℝ) (p : MvPolynomial I F) :
    ∃ M : ℝ, ∀ τ : F →+* ℂ, ∀ z : I → ℂ, (∀ i, ‖z i‖ = r i) →
      ‖eval₂Hom τ z p‖ ≤ M := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨m,hm⟩ := ((finite_conjugates c).image (‖·‖)).bddAbove
    exact ⟨m,fun τ z _ => by
      rw [eval₂Hom_C]
      exact hm ⟨_,⟨τ,rfl⟩,rfl⟩⟩
  | add p q hp hq =>
    obtain ⟨m,hm⟩ := hp
    obtain ⟨l,hl⟩ := hq
    exact ⟨m+l,fun τ z hz => by
      rw [map_add]; exact (norm_add_le ..).trans (add_le_add (hm τ z hz) (hl τ z hz))⟩
  | mul_X p i hp =>
    obtain ⟨m,hm⟩ := hp
    exact ⟨m * r i,fun τ z hz => by
      rw [map_mul,norm_mul,eval₂Hom_X',←hz]
      exact mul_le_mul_of_nonneg_right (hm τ z hz) (norm_nonneg _)⟩

open Hermite

theorem capacity [Algebra.IsAlgebraic ℚ F] (r : Port P n → ℝ)
    (x : P.Assign n) (m : Δ → ℝ) (k : Δ → ℕ) :
    ∃ M, ∀ τ : F →+* ℂ, ∀ z : Port P n → ℂ, (∀ i, ‖z i‖ = r i) →
      Fits m n (A₀.input e u τ z x) (A₀.twist τ z) k M := by
  choose l hl using fun i =>
    bounded r (A₀.input e u C MvPolynomial.X (n:=n) x i)
  choose p hp using fun i j =>
    bounded r (A₀.damp (F:=F) C MvPolynomial.X (n:=n) i j)
  let d (i) := radius (m i) n (k i)
  obtain ⟨a,ha⟩ := (Set.finite_range fun i => l i * d i).bddAbove
  refine ⟨max a (∑ i, d i * ∑ j, p i j * d j),fun τ z hz y hy => ⟨?_,?_⟩⟩
  · intro i
    have h := hl i τ z hz
    rw [map_input,show (eval₂Hom τ z).comp C = τ from RingHom.ext (eval₂Hom_C τ z),
      show (eval₂Hom τ z) ∘ MvPolynomial.X = z from _root_.funext (eval₂Hom_X' τ z)] at h
    rw [norm_mul]
    exact le_max_of_le_left ((mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans
      ((congrArg (l i * ·) (hy i)).le.trans (ha ⟨i,rfl⟩)))

  · refine le_max_of_le_right <| (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_mul,show ‖y i‖ = d i from hy _]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (sum_le_sum fun j _ => ?_)) (sqrt_nonneg _)
    rw [norm_mul,show ‖y j‖ = d j from hy _]
    refine mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)
    have h := hp i j τ z hz
    simp only [damp,Matrix.of_apply,map_mul,map_neg,map_twist,
      show (eval₂Hom τ z).comp C = τ from RingHom.ext (eval₂Hom_C τ z),
      show (eval₂Hom τ z) ∘ MvPolynomial.X = z from _root_.funext (eval₂Hom_X' τ z),
      eval₂Hom_C,map_inv₀,map_natCast,map_ofNat] at h
    simpa [taper,div_eq_mul_inv] using h

#print axioms capacity
end Bank
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
