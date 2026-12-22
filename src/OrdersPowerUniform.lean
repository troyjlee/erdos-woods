import SelectedArchiveRotate
import SpectralSourceCircuit
import SpectralPacketBatch

/-! # A pulled or rotated source has the same mean square -/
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

namespace Raw

theorem rotate_power (z : Raw K b A q) (σ : Gal(K/ℚ)) (h : Active.Energy j z r) :
    Active.Energy j (z.rotate σ) r := by
  refine le_trans (le_of_eq ?_) h
  refine expect_congr rfl fun i _ => expect_congr rfl fun x _ => ?_
  exact Fintype.expect_equiv (Readings.twistEmbedding σ⁻¹) _ _ fun _ => rfl

theorem pull_power (z : Raw K b A q) {f : Y → X} (hf : E.Local A f) (hu : UniformMap f)
    (h : Active.Energy j z r) : Active.Energy j (z.pull hf) r := by
  refine le_trans (le_of_eq ?_) h
  refine expect_congr rfl fun i _ => ?_
  exact hu.average (fun x => 𝔼 σ : K →+* ℂ, ‖σ (z.val j i x)‖^2)

end Raw
variable {χ Ω : Type} [Fintype Ω]
namespace PacketBatch

theorem raw_power (B : PacketBatch K b q χ Ω) (i : Ω)
    (h : ∀ [Fintype (B.src i).X], Active.Energy j (B.src i).signal r) :
    Active.Energy j (B.rawSignal i) r := by
  let := Fintype.ofFinite (B.src i).X
  have hu : UniformMap (fun z : B.Space => z.1 i) :=
    (UniformMap.coord (fun l => (B.src l).X) i).comp UniformMap.fst
  refine le_trans (le_of_eq ?_) h
  refine expect_congr rfl fun k _ => ?_
  exact hu.average (fun x => 𝔼 σ : K →+* ℂ, ‖σ ((B.src i).signal.val j k x)‖^2)

#print axioms raw_power
end PacketBatch
end ErdosWoods.Comparison.Orders.Tree
