import SelectedCascadePerLane
/-! Disappearance of the marked terminal payments under independent dilations. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Sensor Mux Jacobi Jacobi.Trail Carriers Ledger Profile
namespace Pack

variable {K X E J : Type} [Field K] [NumberField K]
  {A : Env X} (B : J → Block K A) (Q : Mux K A Unit E 1) {κ : ℝ} (hk : 0 < κ)

variable [Fintype E] [Fintype J] (g : Factor) (n : ℕ)


open Filter Topology

def remnant (b : Band) (n : ℕ) :=
  ratio b ^ (n+1) * ((1 - eulerMascheroniConstant)/2)

def ends :=
  ∑ d : Rows B, (mount B Q hk).weight (.inl d) * remnant (mainBand B hk d) n /
    length (mainBand B hk d) n

theorem edgeCost :
    (∑ d : active B E n, Atlas.tail (gridAt B Q hk g n) d) =
      total B Q hk g n * ends B Q hk n := by
  rw [← includeMain.sum_comp,Fintype.sum_sigma,ends,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  refine Eq.trans ?_ (per_lane g n (mount B Q hk) (.inl d) (remnant (mainBand B hk d) n))
  refine sum_congr rfl fun f _ => ?_
  change Atlas.tail (gridAt B Q hk g n) ⟨.inl d,f⟩ = _
  simp [Atlas.tail,Atlas.lastMass,massAt,gridAt,grid,stretch,mount,solo,remnant]
  ring

theorem fades (b : Band) (c : ℝ) :
    Tendsto (fun k => c * remnant b k / length b k) atTop (𝓝 0) := by
  have h₁ := (tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_pos b).le
    (ratio_lt b)).comp (tendsto_add_atTop_nat 1)
  have h₂ : Tendsto (length b) atTop (𝓝 ((1-ratio b)⁻¹)) := by
    unfold length
    simp only [Fin.sum_univ_eq_sum_range (fun j => ratio b^j)]
    exact (hasSum_geometric_of_lt_one (ratio_pos b).le
      (ratio_lt b)).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  simpa only [remnant,Function.comp_apply,mul_zero,zero_mul,zero_div] using!
    ((h₁.mul_const ((1-eulerMascheroniConstant)/2)).const_mul c).div h₂
      (inv_ne_zero (sub_pos.mpr (ratio_lt b)).ne')

omit [Fintype E] in
theorem ends_limit : Tendsto (ends B Q hk) atTop (𝓝 0) := by
  unfold ends
  simpa only [sum_const_zero] using! tendsto_finsetSum univ
    (fun d _ => fades (mainBand B hk d) ((mount B Q hk).weight (.inl d)))

#print axioms edgeCost
#print axioms ends_limit
end Pack
end ErdosWoods.Comparison.Orders.Cascade
