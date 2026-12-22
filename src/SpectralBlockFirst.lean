import SpectralUniformMap
import SpectralContext
import SelectedCascadeLiteral

/-!
# Adding an independent alphabet preserves every simultaneous charge
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Real Finset OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {X Y : Type} [Finite X] [Nonempty X]
  [Finite Y] [Nonempty Y] {A : Env X} (E : Env Y)
  {κ : ℝ} (hk : 0 < κ)
namespace Block
variable (B : Block K A)

def first : Block K (A.prod E) where
  D := B.D
  I := B.I
  x i := B.x i ∘ Prod.fst
  typed i := (B.typed i).comp Env.local_fst
  band := B.band
  top := B.top
  gauge := B.gauge

omit [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] in
theorem test_first :
    (B.first E).test hk = (B.test hk).pull Env.local_fst := by
  simp only [test,map_sum,Test.win,Test.pull_run,Cmd.pull]
  rfl

omit [Nonempty X] in
theorem fee_first :
    (B.first E).fee = B.fee := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite (X × Y)
  simp only [fee,first]
  congr 1
  refine expect_congr rfl fun σ _ => ?_
  rw [Gauge.node,Gauge.node,Gauge.moment,Gauge.moment]
  suffices h : (𝔼 p : X × Y, (B.gauge σ).value (B.arch σ p.1)) =
      𝔼 x : X, (B.gauge σ).value (B.arch σ x) by
    congr 4
  exact Tree.UniformMap.fst.average (fun x => (B.gauge σ).value (B.arch σ x))

#print axioms fee_first
end Block
end ErdosWoods.Comparison.Orders.Cascade
