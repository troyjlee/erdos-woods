import SelectedCascadeRim
/-! Geometric truncation on a moving family of contractive matrices. -/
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

section
variable [DecidableEq D]

theorem sum_inverse {α : Type} {l : Filter α} {n : α → ℕ}
    {M : α → Matrix D D ℂ} {A : Matrix D D ℂ}
    (hn : Tendsto n l atTop) (ha : Tendsto M l (𝓝 A)) (hs : ‖A‖ < 1) :
    Tendsto (fun i => ∑ j ∈ range (n i), M i ^ j) l (𝓝 (1-A)⁻¹) := by
  obtain ⟨r,hr,hr'⟩ := exists_between hs
  have ht : ∀ᶠ i in l, ‖M i‖ < r := ha.norm.eventually (gt_mem_nhds hr)
  have hz : Tendsto (fun i => M i ^ (n i)) l (𝓝 0) := by
    rcases isEmpty_or_nonempty D with hh|hh
    · convert (tendsto_const_nhds (x := (0:Matrix D D ℂ)) (f:=l)) using 1
      exact Subsingleton.elim _ _
    refine squeeze_zero_norm' ?_ ((tendsto_pow_atTop_nhds_zero_of_lt_one
      ((norm_nonneg _).trans hr.le) hr').comp hn)
    exact ht.mono fun i hi => (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hi.le _)
  have hdet : IsUnit (1-A).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_one_sub_of_norm_lt_one hs)
  have hi : ContinuousAt Inv.inv (1-A) := by
    apply continuousAt_matrix_inv
    simpa only [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
      using (continuousAt_inv₀ hdet.ne_zero)
  have hlim := ((tendsto_const_nhds (x := (1:Matrix D D ℂ))).sub hz).mul
    (hi.tendsto.comp ((tendsto_const_nhds (x := (1:Matrix D D ℂ))).sub ha))
  rw [sub_zero,one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [ht] with i hi'
  change (1-M i^n i) * (1-M i)⁻¹ = _
  rw [←geom_sum_mul_neg,Matrix.mul_assoc,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp
    (isUnit_one_sub_of_norm_lt_one (hi'.trans hr'))),mul_one]

end
#print axioms sum_inverse
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
