import SelectedCascadeAccess
import SelectedCascadeClear
/-! Clear the finite table of denominators once for all assignments. -/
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


open OAI.NumberTheory.ExtendedRiemannHypothesis
  OAI.NumberTheory.Transcendence.Tensor
variable [Finite X] [Fintype J] [Fintype D]
  [Algebra.IsAlgebraic ℚ F]

def factor (n : ℕ) :=
  (clear_all (fun (d : Δ) x =>
    A₀.input e u C MvPolynomial.X (n:=n) x d)).choose

theorem factor_pos (n : ℕ) : 0 < A₀.factor e u n :=
  (clear_all _).choose_spec.1

def pulse (n : ℕ) : Pulse (Port P n) F (P.Assign n) D where
  y d x :=
    if hd : d ∈ Δ then
      C (A₀.factor e u n:F) * A₀.input e u C MvPolynomial.X (n:=n) x ⟨d,hd⟩
    else idle e C MvPolynomial.X (n:=n) d x
  integral d x := by
    split
    · exact (clear_all _).choose_spec.2 _ x
    refine (intPoly _ _).sum_mem fun t _ => mul_mem (intPoly_X _) (intPoly_C ?_)
    exact (P.rig e 1 0 true n).integral d t x

variable {B' : Type} [Field B'] (a : Arena F B') (w : Port P n → ℝ)

theorem read (d : Δ) (x : P.Assign n) :
    (A₀.pulse e u n).read a w d x =
      (A₀.factor e u n:B') * A₀.input e u a.emb (a.x w) x d := by
  simp only [Pulse.read,pulse,d.property,dite_true]
  rw [map_mul,Arena.eval_C,map_natCast,map_input]
  rw [show (a.eval w).comp C = a.emb from RingHom.ext (a.eval_C _),
    show a.eval w ∘ MvPolynomial.X = a.x w from funext (a.eval_X _)]

theorem omit_read (d : D) (hd : d ∉ Δ) (x : P.Assign n) :
    (A₀.pulse e u n).read a w d x = idle e a.emb (a.x w) d x := by
  simp only [Pulse.read,pulse,hd,dite_false]
  rw [map_idle]
  rw [show (a.eval w).comp C = a.emb from RingHom.ext (a.eval_C _),
    show a.eval w ∘ MvPolynomial.X = a.x w from funext (a.eval_X _)]

#print axioms read
end Bank
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
