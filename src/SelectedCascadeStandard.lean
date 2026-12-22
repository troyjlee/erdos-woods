module
public import OAI.NumberTheory.Beal.WindowProtocol.Balance
import all OAI.NumberTheory.Beal.WindowProtocol.Balance
import all OAI.NumberTheory.Beal.WindowProtocol.RMS
import all OAI.NumberTheory.Beal.PowerPrice.Torus

/-! The unchanged one-channel estimates from the ordinary window protocol. -/
public section
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Sensor

theorem signs {ν ι : Type} [Fintype ι] [Fintype (ν → Bool)]
    (v : ι → ν) (hv : Function.Injective v) (z : ι → ℂ) :
    (𝔼 d : ν → Bool, ‖∑ i, if d (v i) then -z i else z i‖ ^ 2) = ∑ i, ‖z i‖ ^ 2 :=
  PowerPrice.sign_energy v hv z

theorem ordinary_sensor (B : Band) (N : ℕ) (c d : ℝ) {κ : ℝ} (hk : 0 < κ) (α : ℝ) :
    κ * PowerPrice.rate α -
      (∑ j : Fin (N+1), prob B j * (κ * (α + (log (prob B j)/2 - c - d)))) ≤
        κ * (psi (ratio B) + c + d + exp (-2*α)/2) :=
  Mux.sensor_balance B N c d hk α

theorem page_mean {K X J D : Type} [Field K] [NumberField K]
    {A : Env X} {N : ℕ} (P : Mux K A J D N)
    [Finite X] [Nonempty X] [Fintype J] [Fintype D] {b : ℝ}
    [Fintype (P.Assign b)] (s : J) (f : X → ℝ) :
    letI := Fintype.ofFinite X
    (𝔼 x : P.Assign b, f (x.1 s)) = 𝔼 x, f x :=
  Mux.marginal P s f

end ErdosWoods.Comparison.Orders.Cascade
