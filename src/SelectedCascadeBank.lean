import SelectedCascadeVoices
import SelectedCascadeLiteralize
/-! A simultaneous polynomial recipe over the local coefficient ring. -/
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

structure Bank (P : Mux K A J D N) (Δ : Finset D) (v : FinPlace K) where
  kit : Kit Δ N (MvPolynomial (Point Δ N) (localRing v))
  sparse : kit.Sparse (board P Δ)

variable {P e} {v : FinPlace K} {n : ℕ}
open MvPolynomial
namespace Bank
variable (A₀ : Bank P Δ v) (e : K →+* F) {R R' : Type} [CommRing R] [CommRing R']
  (u : Gal(K/ℚ)) (f : F →+* R) (z : Port P n → R)


def edgeVar (P : Mux K A J D N) (n : ℕ) (i : Point Δ N) : Port P n :=
  some (.inl ⟨i.1,(i.2,none)⟩)

def pins (Δ : Finset D) (z : Port P n → R) : Point Δ N → R :=
  z ∘ edgeVar P n

def matrix :=
  A₀.kit.map (eval₂Hom (f.comp (put v F)) (pins Δ z))

def srcs (Δ : Finset D) (x : P.Assign n) : Point Δ N → R :=
  fun i => f (tap P e i.1 i.2 x)

def duals (Δ : Finset D) (x : P.Assign n) : Point Δ N → R :=
  fun i => f (mate P e u i.1 i.2 x)

def input (x : P.Assign n) : Δ → R :=
  (A₀.matrix f z).output (board P Δ) (pins Δ z) (1-z none)
    (srcs e f Δ x) (duals e u f Δ x)

def twist : Matrix Δ Δ R :=
  (A₀.matrix f z).hessian (pins Δ z) (1-z none)

def idle (d : D) (x : P.Assign n) : R :=
  ∑ t, sig (z ∘ some) d t * f (P.coefficient e true n d t x)

variable (g : R →+* R')

omit [IsAlgClosed F] in
private theorem compose :
    g.comp (eval₂Hom (f.comp (put v F)) (pins Δ z)) =
    eval₂Hom ((g.comp f).comp (put v F)) (pins Δ (g ∘ z)) := by
  ext i <;> simp [pins]

omit [IsAlgClosed F] in
theorem map_matrix :
    (A₀.matrix f z).map g = A₀.matrix (g.comp f) (g ∘ z) := by
  change A₀.kit.map (g.comp (eval₂Hom (f.comp (put v F)) (pins Δ z))) = _
  rw [compose]; rfl

theorem map_input (x : P.Assign n) (d : Δ) :
    g (A₀.input e u f z x d) = A₀.input e u (g.comp f) (g ∘ z) x d := by
  rw [input, Kit.map_output, map_matrix,map_sub,map_one]
  rfl

omit [IsAlgClosed F] in
theorem map_twist (d d' : Δ) :
    g (A₀.twist f z d d') = A₀.twist (g.comp f) (g ∘ z) d d' := by
  rw [twist, Kit.map_hessian, map_matrix,map_sub,map_one]
  rfl

omit [NumberField K] in
theorem map_idle (d : D) (x : P.Assign n) :
    g (idle e f z d x) = idle e (g.comp f) (g ∘ z) d x := by
  simp only [idle,map_sum,map_mul]
  rfl

#print axioms map_input
end Bank
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
