import SelectedCascadeAtlasSheet
/-! Exact gate costs and their geometric terminal terms. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Jacobi Jacobi.Trail Sensor Profile
namespace Carriers

variable {K X D J : Type} [Field K] {A : Env X} {N : ℕ}
  {P : Mux K A J D N} {Δ : Finset D}
  {I : Type} {Y : I → Type}

namespace Atlas
open Ledger
variable [Fintype I] [∀ i, Fintype (Y i)] (a : Atlas P Δ Y)


variable (G : a.Data) (h : Separated P Δ)

def massL (i : I) (x : Y i) :=
  let r := a.key ⟨i,x⟩; massAt P r.1 r.2.castSucc

def massR (i : I) (x : Y i) :=
  let r := a.key ⟨i,x⟩; massAt P r.1 r.2.succ

theorem mainSum :
    (∑ d : Δ, ∑ j, mainCost (a.gate G h) d j) =
      ∑ i, ∑ x : Y i, vertex (a.massL i x) (a.massR i x) ((G i).L x x) ((G i).U x x) := by
  let f (p : Hop Δ N) := mainCost (a.gate G h) p.1 p.2
  rw [←Fintype.sum_prod_type (f:=f),←a.key.sum_comp,Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => sum_congr rfl fun x _ =>
    congrArg₂ (vertex _ _) (a.left G h i x) (a.right G h i x)

def tail (P : Mux K A J D N) (d : D) :=
  lastMass P d * (1 - eulerMascheroniConstant)/2

theorem endCost (d : Δ) :
    lastMass P d/2 + tailCost (a.gate G h) d = tail P d := by
  change lastMass P d/2 + (fuel (lastMass P d) - lastMass P d * _) = _
  rw [a.last, log_sqrt (lastMass_pos P d).le, fuel, tail]
  ring

variable [Finite X] [Nonempty X] [Fintype J] (σ : K →+* ℂ)

def scene (i : I) (x : J → X) (y : Y i) :=
  Bank.clean P Δ σ x (src (a.key ⟨i,y⟩))

omit [Fintype I] [Nonempty X] in
theorem tailMoment (d : Δ) :
    (a.full G (.inr d)).moment
      (fun x y => Bank.clean P Δ σ x (a.location ⟨.inr d,y⟩)) = lastMass P d/2 := by
  change (Gauge.terminal (lastMass_pos P d) (fun _ => (board P Δ).freq (tip d))).moment
      (fun x _ => Bank.clean P Δ σ x (tip d)) = _
  simp [Gauge.moment,Gauge.value,Gauge.terminal,Bank.clean,tip,Mux.carrier]

omit [Nonempty X] in
theorem price_eq :
    principal σ (a.gate G h) =
      (∑ i, (G i).paid (a.scene σ i) (a.massL i) (a.massR i)) + ∑ d : Δ, tail P d := by
  rw [principal,sum_add_distrib,a.mainSum G h]
  have hm : (a.gate G h).toGauge.moment (Bank.clean P Δ σ) =
      (∑ i, (G i).moment (a.scene σ i)) + ∑ d : Δ, lastMass P d / 2 := by
    rw [gate,Gauge.patch_moment,Fintype.sum_sum_type]
    simp_rw [a.tailMoment G σ]
    rfl
  simp only [hm,Gauge.paid,←a.endCost G h,sum_add_distrib]
  ring

#print axioms price_eq
end Atlas
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
