import SelectedCascadeJoint
/-! The simultaneous table now supplies an actual Gauss deformation of the wired trial. -/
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


variable [IsGalois ℚ K] [Finite X] [Nonempty X] [Fintype J] [Fintype D]
  (T : ℝ) (h : ℕ) (hf : Full P Δ) (hh : Nat.card (P.Assign n) ≤ h)

def deform (hf : Full P Δ) (hh : Nat.card (P.Assign n) ≤ h) :
    Deform K (edge P (armed Δ) e T n).pull.trial where
  entry w x k := A₀.joint e (mirror w) MvPolynomial.C MvPolynomial.X h x k
  specialize w x k := by
    let a := atOne F (Var (P.Assign n) P.Term)
    have hC : a.comp C = C := by
      apply RingHom.ext
      exact fun y => atOne_C y
    have hX : (a ∘ MvPolynomial.X) ∘ some = MvPolynomial.X := by
      funext i
      exact atOne_X i
    refine (A₀.mapped (n:=n) e (mirror w) C MvPolynomial.X h x k a).trans ?_
    refine (A₀.plain (n:=n) e (mirror w) (a.comp C) (a ∘ MvPolynomial.X)
      h x k hf atOne_extra hh (Nat.card_pos.trans_le hh)).trans ?_
    simp only [hC, original,hX]
    rfl

#print axioms deform
end Bank
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
