import SelectedCascadeTicket
/-! All required cold assumptions hold eventually for a fixed set of marked shifts. -/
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


structure Dedicated (P : Mux K A J D N) (Δ : Finset D) : Prop extends Full P Δ where
  delta (d : Δ) : (P.win d).tau = 0
  ages : Separated P Δ

omit [NumberField K] in
theorem room_above (P : Mux K A J D N) : ∃ F, room P F := by
  have h : ∀ᶠ F : ℝ in atTop, 0 ≤ F ∧ ∀ d j, -F ≤ P.top d j := by
    refine (eventually_ge_atTop 0).and (eventually_all.mpr fun d =>
      eventually_all.mpr fun j => ?_)
    exact (eventually_ge_atTop (-P.top d j)).mono fun _ hh => by linarith only [hh]
  exact h.exists

variable [Fintype J] [Bose]

theorem commissioned {κ : ℝ} (v : FinPlace K) (β : D → Fin (N+1) → ℝ)
    (hd : Dedicated P Δ) (hc : 0 ≤ c) :
    ∀ᶠ T in atTop, Nonempty (Door (book P v κ β) Δ T c) := by
  let Q := book P v κ β
  obtain ⟨F,hF⟩ := room_above P
  have hw : 0 ≤ c+1 := by positivity
  have ho : Opened Q Δ F := by
    refine ⟨fun d h => hd.free ⟨d,h⟩,fun _ _ => by simp [Win.slope],?_,hF⟩
    intro d h
    simp [Q,book,Mux.discount,hd.delta ⟨d,h⟩]
  have he (d) : ∀ᶠ t : ℝ in atTop, 2*c ≤ P.floorScore Q.h t d := by
    have h₁ : Tendsto (fun t : ℝ => t*t) atTop atTop :=
      tendsto_id.atTop_mul_atTop₀ tendsto_id
    simpa [Mux.floorScore,Mux.height,sq,Q,book] using
      (h₁.atTop_mul_const (P.base d).pos).eventually (eventually_ge_atTop (2*c))
  filter_upwards [Plot.wide Q F hw ho hd.ages,
    eventually_settled Q one_pos,eventually_all.mpr he] with T ht ht' ht''
  obtain ⟨C,hc',hu⟩ := ht
  exact ⟨C,hc',hu,ht'.1,hc,ht''⟩

#print axioms commissioned
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
