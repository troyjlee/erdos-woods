import SelectedCascadeAlign
/-! All first-state obligations discharged uniformly in the height parameter. -/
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


variable [Finite X] [Nonempty X] [Fintype J] {κ α M : ℝ} [IsGalois ℚ K]

def Furnished (e : K →+* F) (hd : Dedicated P Δ) (hk : 0 < κ)
    (r : (K →+* ℂ) → Point Δ N → ℝ) (a : InfinitePlace K → Bank P Δ v)
    (α M c : ℝ) : Prop :=
  ∀ T : ℝ, ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < (n:ℝ),
    ∃ (h : ℕ) (hh : Nat.card (P.Assign n) ≤ h) (g : (K →+* ℂ) → ℝ)
      (I : Type) (_ : Fintype I) (_ : Nonempty I) (tw : I → Twist F (Var (P.Assign n) P.Term)),
      (𝔼 σ, g σ) ≤ n*c ∧ (Bank.give e a T h hd.toFull hh).Costed e
        (atmosphere P α r T M e hn hk) g tw

variable [Bose] [Algebra.IsAlgebraic ℚ F]

theorem furnish {S : Gauss.System e} (Z : Zoom S) (hd : Dedicated P Δ) (hk : 0 < κ)
    (r : (K →+* ℂ) → Point Δ N → ℝ) (a : InfinitePlace K → Bank P Δ v)
    (hM : 0 ≤ M) (hs : Furnished e hd hk r a α M c) :
    ∀ᶠ T in atTop, Certified Z P (armed Δ) v hk
      (fun σ => pathCost P κ α σ (r σ)) α c T := by

  filter_upwards [eventually_all.mpr (fun σ => commissioned (κ:=κ) v
    (pathCost P κ α σ (r σ)) hd (mul_nonneg hk.le hM))] with T ht
  refine ⟨account (κ:=κ) α r a T M e,fun σ => ?_,?_⟩
  · exact Door.funded Z (ht σ).some (a _) _
  filter_upwards [hs T] with n hn
  intro hp
  obtain ⟨h,hh,g,I,i,ni,tw,hg,hc⟩ := hn hp
  exact Beam.prepare (P.score 1 T 0 0) P.weight α hp hk (-M) (fun σ => rays P α σ (r σ))
    (build P (armed Δ) e T n) (edge P (armed Δ) e T n)
    (Bank.give e a T h hd.toFull hh) tw hg
    (accounting α r a T M e hp hk S hd ht hh) hc

#print axioms furnish
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
