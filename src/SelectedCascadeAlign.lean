import SelectedCascadeAngles
/-! The first state used by the product formula agrees with every cold reading. -/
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

variable {P e} {v : FinPlace K} {n : ℕ} {B : P.Schedule v 0}
  {T c : ℝ} [Fintype D]
open Beam.Links


variable [Finite X] [Nonempty X] [Fintype J] {κ : ℝ}
    (α : ℝ) (r : (K →+* ℂ) → Point Δ N → ℝ)
    (a : InfinitePlace K → Bank P Δ v)
    (T M : ℝ) (e : K →+* F) (hn : 0 < (n:ℝ)) (hk : 0 < κ)

def atmosphere (P : Mux K A J D N) (α : ℝ) (r : (K →+* ℂ) → Point Δ N → ℝ)
    (T M : ℝ) (e : K →+* F) (hn : 0 < (n:ℝ)) (hk : 0 < κ) :=
  Beam.state (P.Assign n) (edge P (armed Δ) e T n).score P.weight α hn hk (le_refl 0)
    (-M) (fun σ => rays P α σ (r σ))

theorem agree (v : FinPlace K) (hd : Dedicated P Δ) (σ : K →+* ℂ) :
    (atmosphere P α r T M e hn hk).first σ =
      first (book P v κ (pathCost P κ α σ (r σ))) Δ T (κ*M) n := by
  funext x
  cases x with
  | none =>
    change κ / (n:ℝ) * (-M) = -(κ*M) / n
    ring
  | some x =>
    simp only [first,rank_eq κ α σ (r σ) v T hd]
    rfl

variable [Algebra.IsAlgebraic ℚ F] [IsGalois ℚ K]

def account (σ : K →+* ℂ) :=
  Door.ticket (e:=e) (a (InfinitePlace.mk σ))
    (mirror (InfinitePlace.mk σ)) (book P v κ (pathCost P κ α σ (r σ))) T (κ*M)

theorem accounting (S : Gauss.System e) (hd : Dedicated P Δ)
    (H : ∀ σ, Nonempty (Door (book P v κ (pathCost P κ α σ (r σ))) Δ T (κ*M)))
    {h : ℕ} (hh : Nat.card (P.Assign n) ≤ h) :
    (Bank.give e a T h hd.toFull hh).Offers S (atmosphere P α r T M e hn hk)
      (fun σ => row (S:=S) P (armed Δ) (account (κ:=κ) α r a T M e σ) n T) := by
  have ha (σ) : Bank.Allows (P:=P) (n:=n) ((atmosphere P α r T M e hn hk).first σ) :=
    (agree α r T M e hn hk v hd σ).symm ▸ (H σ).some.allows n
  convert Bank.receipt a S T h hd.toFull hh ha using 1
  funext σ
  rw [Pulse.display,agree α r T M e hn hk v hd σ]
  rfl

#print axioms accounting
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
