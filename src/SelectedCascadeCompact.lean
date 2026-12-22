import SelectedCascadeError
/-! Simultaneous control of a shrinking correction on compact sets. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open scoped Matrix.Norms.L2Operator
open Matrix
namespace Jacobi
variable {D : Type} [Fintype D]

open Filter Topology

theorem uniform_shrink {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    {S : Set X} (hs : IsCompact S) (P : ℕ → X → ℂ → Prop)
    (h : ∀ {n : ℕ → ℕ} {v : ℕ → X} {z : ℕ → ℂ} {x},
      x ∈ S → Tendsto n atTop atTop → Tendsto v atTop (𝓝 x) → Tendsto z atTop (𝓝 0) →
        ∀ᶠ i in atTop, P (n i) (v i) (z i)) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ S, ∀ z, ‖z‖ ≤ exp (-(n:ℝ)) → P n x z := by
  by_contra hn
  rw [eventually_atTop] at hn
  push Not at hn
  choose m hm v hv z hz hbad using hn
  obtain ⟨x,hx,k,hk,hw⟩ := hs.tendsto_subseq hv
  have ht := (tendsto_atTop_mono hm tendsto_id).comp hk.tendsto_atTop
  have hu := squeeze_zero_norm (fun j => hz (k j))
    (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.comp ht)))
  obtain ⟨j,hj⟩ := (h hx ht hw (z:=z ∘ k) hu).exists
  exact hbad (k j) hj

omit [Fintype D] in
theorem box_compact (M : ℝ) : IsCompact {x : D → ℂ | ∀ i, ‖x i‖ ≤ M} := by
  simpa only [Metric.mem_closedBall,dist_zero_right] using
    (isCompact_pi_infinite (ι:=D) (s:=fun _ => Metric.closedBall (0:ℂ) M)
      fun i => isCompact_closedBall _ _)

namespace Trail.Sheet
variable {N : ℕ} {B : Board D} (g : Sheet B N)

theorem rim_compact {r : ℝ} {m : D → ℝ} (hr : 0 < r) (hh : r < 1)
    (hm : ∀ d, 0 < m d) : IsCompact {v | g.Rim r m v} := by
  have hs : {v | g.Rim r m v} = {v : Point D N → ℂ |
      ∀ i, v i ∈ Metric.sphere 0 (g.radius r m i)} := by
    ext v
    simp only [Set.mem_ofPred_eq,Metric.mem_sphere,dist_zero_right]
    exact ⟨fun h => h.norm,fun h => ⟨hr,hh,hm,h⟩⟩
  rw [hs]
  exact isCompact_pi_infinite fun i => isCompact_sphere _ _

end Trail.Sheet
#print axioms uniform_shrink
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
