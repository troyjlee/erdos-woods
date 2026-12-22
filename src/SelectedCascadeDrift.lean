import SelectedCascadeRootBias
/-! The first and second moment biases of the seed tend to zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


namespace Noise
open Filter Topology
open scoped Seed

variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (τ : F →+* ℂ)


local instance (b : ℝ) : Fintype (Seed.Index b) := Fintype.ofFinite _

private theorem bounds {q k : ℕ} (hq : 1 < q) :
    0 ≤ bias q k ∧ bias q k ≤ 1 := by
  unfold bias
  split
  · exact ⟨zero_le_one,le_rfl⟩
  exact ⟨by positivity,inv_le_one_of_one_le₀ (by exact_mod_cast hq.le)⟩

theorem vanish {k : ℕ} (hk : 0 < k) :
    Tendsto (fun b : ℝ => drift b k) atTop (𝓝 0) := by
  let two : Nat.Primes := ⟨2,Nat.prime_two⟩
  have hq := (Seed.tends_q two).comp Seed.tends_cutoff
  have hi : Tendsto (fun b : ℝ => (Seed.q two (Seed.cutoff b) : ℝ)⁻¹)
      atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hq)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
  · exact .of_forall fun b => prod_nonneg fun p _ => (bounds (Seed.one_lt_q ..)).1

  filter_upwards [hq.eventually (eventually_gt_atTop (k+1)),
    Seed.tends_cutoff.eventually (eventually_gt_atTop two.val)] with b he ht
  let p : Seed.Index b := ⟨two,ht⟩
  change k+1 < Seed.q two (Seed.cutoff b) at he
  have hn : ¬ Seed.q two (Seed.cutoff b)-1 ∣ k :=
    fun hd => (Nat.not_le_of_gt (by omega)) (Nat.le_of_dvd hk hd)
  let f (j : Seed.Index b) := bias (Seed.q j.val (Seed.cutoff b)) k
  have hi (i) : 0 ≤ f i ∧ f i ≤ 1 := bounds (Seed.one_lt_q ..)
  unfold drift
  rw [← mul_prod_erase _ _ (mem_univ p)]
  refine (mul_le_of_le_one_right (hi p).1
    (show (∏ i ∈ univ.erase p, f i) ≤ 1 by
      simpa using (prod_le_prod₀ (s:=univ.erase p) (f:=f) (g:=fun _ => 1)
        (fun i _ => (hi i).1) (fun i _ => (hi i).2)))).trans_eq ?_
  simp [f,bias,p,hn]

#print axioms vanish
end Noise
end ErdosWoods.Comparison.Orders.Cascade
