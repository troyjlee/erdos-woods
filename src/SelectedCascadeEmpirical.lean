import SelectedCascadeBatch

/-!
# Empirical comparison with a joint deformation

The asymmetric first cold state is controlled by any body that
simulates the joint observations. The second cold state and all
finite-place prices still use the original trial.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open Gauss Filter Topology

variable {K A ν X J : Type} [Field K] [NumberField K] [Field A] [Fintype X] [Nonempty X]
  {i : K →+* A} {S : Gauss.System i} {T : Trial A ν X} {n : ℕ}
namespace Deform
variable [CharZero A] [Algebra.IsAlgebraic ℚ A] [Finite ν] [Costs]
    {Q : Deform K T} {d : Shift K ν}
    {B : (K →+* ℂ) → Body S.cold.lab X} {M : (K →+* ℂ) → ℝ}
    [Fintype J] [Nonempty J] {a : J → Twist A ν}

theorem stage (hS : Core S) (ho : Q.Offers S d B) (hc : Q.Costed i d M a)
    (V : Finset (FinPlace K)) (R : Rows X) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in atTop, d.Formula S V (fun σ => (1+ε) * M σ + T.dim)
      (T.stage S.arena R r)
      (fun σ => ((seen T S (B σ)).backed R r).ord - r * R.base)
      (T.stage S.arena R r S.cold d.w - ε) := by
  filter_upwards [Costs.concentration R (T.body_sep S.arena S.cold d.w) ε he] with r hr
  obtain ⟨n,U,hn,hU,hl,ht⟩ := hr
  let := Fintype.ofFinite (T.batchTape R r U).idx
  have h := Shift.rotated hS (T.batchTape_ne R r hU) (T.batchTape_int R r U)
    (Q:=Q.project R r U) (Q.batch_atOne R r U) (hc.rotate he ht R r) (T.batchTape R r U).lay V
  refine h.transfer hS (Nat.cast_pos.mpr hn) (hS.bounded_poly _) (hS.bounded_stage T R r)
    (fun p _ w => ?_) (fun σ => ?_)
  · simp only [System.polyProf, ← T.batchTape_ord, Trial.stage]
    apply (sub_le_sub (Costs.ord_batch_le _ _ _ hU) hl).trans
    exact le_of_eq (by ring)
  · unfold Shift.firstCost Trial.stage
    rw [← T.batchTape_ord]
    apply (sub_le_sub (Q.batch_bound hS ho R r hU σ) hl).trans
    exact le_of_eq (by ring)

theorem empirical (hS : Core S) (ho : Q.Offers S d B) (hc : Q.Costed i d M a)
    (V : Finset (FinPlace K)) :
    d.Formula S V (fun σ => M σ + T.dim) (T.price S.arena)
      (fun σ => (seen T S (B σ)).cost T.env)
      (S.coldPrice T d.w) := by
  refine Shift.Formula.epsilon (fun ε σ => (1+ε)*M σ+T.dim) (fun σ => ?_) ?_
  · have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using ((h0.const_add 1).mul_const (M σ)).add_const T.dim
  intro ε he
  obtain ⟨R,hR⟩ := T.env.rows_exists
  refine Shift.Formula.limit atTop (fun _ => tendsto_const_nhds) (fun σ => ?_)
    (T.tendsto_stage _ hR.symm _) (fun v => hS.tendsto_stage T hR.symm _ v _)
    ((T.tendsto_stage _ hR.symm _ _).sub_const ε) (stage hS ho hc V R he)
  rw [← hR]
  exact Costs.tendsto_cost R (seen_sep (B σ))

theorem pay (hS : Core S) (ho : Q.Offers S d B) (hc : Q.Costed i d M a)
    (V : Finset (FinPlace K)) :
    (∑ v ∈ V, v.place.weight * S.mean v d.t (S.loss T d.w)) ≤
      𝔼 σ, (d.t * (M σ + T.dim)
        + ((seen T S (B σ)).cost T.env - S.coldPrice T d.w)
        + d.q * (S.coldPrice T (d.second σ) - S.coldPrice T d.w)) := by
  simp_rw [add_assoc (d.t * _) _ _]
  exact empirical hS ho hc V

#print axioms pay
end Deform
end ErdosWoods.Comparison.Orders.Cascade
