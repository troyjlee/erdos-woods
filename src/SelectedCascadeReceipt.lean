import SelectedCascadeAcquire
import SelectedCascadeAccrue
/-! A single family of inputs for the first valuation and the displayed test. -/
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


variable [Finite X] [Nonempty X] [Fintype J] [Fintype D] [Algebra.IsAlgebraic ℚ F]
  [IsGalois ℚ K] (a : InfinitePlace K → Bank P Δ v)

def showAt (τ : K →+* ℂ) :=
  (a (InfinitePlace.mk τ)).pulse e (mirror (InfinitePlace.mk τ)) n

def give (T : ℝ) (h : ℕ) (hf : Full P Δ) (hh : Nat.card (P.Assign n) ≤ h) :
    Deform K (edge P (armed Δ) e T n).pull.trial where
  entry w := ((a w).deform (n:=n) e T h hf hh).entry w
  specialize w := ((a w).deform (n:=n) e T h hf hh).specialize w

variable {e} (S : Gauss.System e) (T : ℝ) (h : ℕ)
  (hf : Full P Δ) (hh : Nat.card (P.Assign n) ≤ h)

theorem receipt {d : Shift K (Var (P.Assign n) P.Term)}
    (ha : ∀ σ, Allows (P:=P) (n:=n) (d.first σ)) :
    (give e a T h hf hh).Offers S d
      (Pulse.display (build P (armed Δ) e T n) S d (showAt e (n:=n) a)) := by
  apply Pulse.offers (h:=Mux.height 1 T)
  · exact fun _ => rfl
  · exact fun _ => rfl
  · exact fun σ => (a (InfinitePlace.mk σ)).pulse_small (mirror (InfinitePlace.mk σ)) S (ha σ)
  intro σ k
  let w := d.first σ
  let U := a (InfinitePlace.mk σ)
  let q := mirror (InfinitePlace.mk σ)
  let j : Powers P n := k

  have h₀ : S.arena.eval w ∘ MvPolynomial.X = S.arena.x w :=
    funext (S.arena.eval_X _)
  have h₁ : (S.arena.eval w).comp C = S.arena.emb :=
    RingHom.ext (S.arena.eval_C _)
  have hx (x : P.Assign n) : S.arena.eval w
      (U.joint e q C MvPolynomial.X h x j) = U.joint e q S.arena.emb (S.arena.x w) h x j :=
    (U.mapped e q C MvPolynomial.X h x j (S.arena.eval w)).trans (by rw [h₀,h₁])
  change (fun x => S.arena.eval w (U.joint e q C MvPolynomial.X h x j)) ∈
    Site.ring S.cold.lab ((U.pulse e q n).read S.arena w)
  rw [funext hx]
  exact U.offered q S (ha σ) h j

#print axioms receipt
end Bank
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
