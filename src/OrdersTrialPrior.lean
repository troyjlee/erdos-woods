import SpectralTrialWeight
import OrdersPriorRemote

/-! Average the prior shortfall after paying the actual near and remote depths. -/
set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Discount.Trial
open Finset NumberField OAI.NumberTheory.Beal WindowPrice
open scoped Classical BigOperators
attribute [local instance] Trial.finite Trial.nonempty Trial.blocks Trial.cells
variable {K : Type} [Field K] [NumberField K]
    {S B J : Type} [Fintype S] [Fintype B] [Fintype J]
    [Nonempty S] [Nonempty B] [Nonempty J]
    {m : ℝ} (F : S × B × J → Trial K)
    (hF : ∀ i, (F i).factor = weight S B J m)
    (hm : 0 < m)



open Real ErdosWoods.Comparison.Orders.Tree Tree.Tuning
open OAI.NumberTheory.Transcendence.Arith
variable {G : ℕ} (s : Shape) (C : TestPrice K)
    (small : Finset (FinPlace K)) (remote : B → Finset (FinPlace K))
    (d : ∀ b, Disjoint small (remote b))
    (hs : (∑ v ∈ small, v.place.weight) ≤ G)
    (hr : ∀ b, (∑ v ∈ remote b, v.place.weight * (log v.resPrime.val/v.resPrime.val)) ≤
      (G:ℝ)^10)
    (hh : Radicals.Active.halfPower s ≤ G) (hg : (12:ℝ) ≤ G) (size : ℕ)

def incurred (F : Trial K) (s : Shape) (C : TestPrice K)
    (small remote : Finset (FinPlace K)) (G size : ℕ) (m : ℝ) : Prop :=
  F.prior C ≤ (∑ v ∈ small ∪ remote, v.place.weight * priorDepth s small remote G v) *
       (m * size * (2 * (G:ℝ)^110))

include hF hm d hs hr hh hg in
theorem prior_bound
    (hf : ∀ σ b j, (F (σ,b,j)).incurred s C small (remote b) G size m) :
    avg univ F (fun t => t.prior C) ≤ size * (2/(G:ℝ)^70) := by
  rw [uniform F hF]
  refine expect_le univ_nonempty fun σ _ => expect_le univ_nonempty fun b _ =>
    expect_le univ_nonempty fun j _ => (div_le_iff₀ hm).mpr ?_
  rw [mul_comm _ m,←mul_assoc]
  exact (show _ ≤ _ from hf σ b j).trans (Program.prior_bound_normal small (remote b)
    (d b) hs (hr b) hh hg (by positivity))

open Filter
theorem prior_eventually (size : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ G : ℕ in atTop, size * (2/(G:ℝ)^70) ≤ δ := by
  have h : Tendsto (fun G : ℕ => size * (2/(G:ℝ)^70)) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x:=(size:ℝ))).mul
        (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (70:ℕ) ≠ 0)).comp
          tendsto_natCast_atTop_atTop) :
          Tendsto (fun G : ℕ => 2/(G:ℝ)^70) atTop (nhds 0))
  exact h.eventually (ge_mem_nhds hd)

#print axioms prior_bound
#print axioms prior_eventually
end ErdosWoods.Comparison.Orders.Discount.Trial
