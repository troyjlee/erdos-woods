import OrdersPowerUniform

/-! # Pullback in the main arm of a pair of batches -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField Module Real Finset OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Discount Radicals Schedule
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {X Y : Type} [Fintype X] [Fintype Y]
  {b : Type} [Fintype b] {A : Env X} {E : Env Y} {η : ℝ} {s : Shape} {I : Sector}
  {q : Direction η s I} {j : s.Leaf} {r : ℝ}


namespace PacketBatch
variable {χ Ω : Type} [Fintype Ω]

theorem pair_power (L U : PacketBatch K b q χ Ω) (i : Ω) (σ : Gal(K/ℚ))
    (h : Active.Energy j ((L.rawSignal i).rotate σ) r) :
    Active.Energy j (((L.rawSignal i).pull (E:=L.env.prod U.env) Env.local_fst).rotate σ) r := by
  exact Raw.pull_power (E:=L.env.prod U.env) ((L.rawSignal i).rotate σ)
    Env.local_fst UniformMap.fst h

#print axioms pair_power
end PacketBatch
end ErdosWoods.Comparison.Orders.Tree
