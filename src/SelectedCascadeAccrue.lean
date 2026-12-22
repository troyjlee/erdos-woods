import SelectedCascadeIncome
import SelectedCascadeClose
/-! Charging the uniformly small error terms in the joint inequality. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix

open Gauss Filter Topology Asymptotic PowerPrice Sensor

namespace Carriers
variable {K F X D J : Type} [Field K] [NumberField K] [Field F] [CharZero F]
  [IsAlgClosed F] {e : K →+* F} {S : Gauss.System e} (Z : Zoom S)
  [Finite X] [Nonempty X] {A : Env X} [Fintype J] [Fintype D] {N : ℕ}
  (P : Mux K A J D N) (act : D → Bool)
open Ledger Profile

variable {κ : ℝ}

def After (v : FinPlace K) (hk : 0 < κ) (α c : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ (β : (K →+* ℂ) → D → Fin (N+1) → ℝ) (a : ℝ),
    κ*a - (𝔼 σ, toll P (β σ)) ≤
      κ*c + (𝔼 σ, abroad P κ σ) - κ * ∑ i, P.weight i *
        (α - Real.eulerMascheroniConstant/2) + ε ∧
    ∀ᶠ T in atTop, Certified Z P act v hk β α a T

variable [Bose] [Profiles] [Costs]

theorem budget (hf : SensorFormula) (hs : S.Valid)
    (v : FinPlace K) (hn : 0 < N) (hk : 0 < κ)
    {c : ℝ} (h : ∀ᶠ α in atTop, After Z P act v hk α c) :
    Budget Z P act v hk c := by
  filter_upwards [h] with α ha
  intro ε hε
  have he : 0 < ε / 4 := by positivity
  obtain ⟨β,a,hb,hc⟩ := ha (ε/4) he

  filter_upwards [ice Z P act hf hs v _ he,hc,eventually_all.mpr
    (fun σ => eventually_settled (book P v κ (β σ)) he)] with T ht hy hh
  obtain ⟨f,hf',hg⟩ := collect Z P act hs hn hk he ht hh hy
  refine ⟨f,hf'.trans (const_le.mpr ?_),hg⟩
  unfold owed
  linarith only [hb]

#print axioms budget
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
