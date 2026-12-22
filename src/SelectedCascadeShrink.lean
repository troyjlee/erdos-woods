import SelectedCascadeHearing
/-! Quantitative attenuation. Only an upper bound on each absolute
    value is known. We factor off a multiplier of slightly smaller
    valuation, leaving an element of strict positive valuation, hence
    available to the laboratory. The limiting score is unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open ProbeCalculus Sensor Profile Filter Topology
namespace Ledger

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ}


/-- Rescaled score bounded below. -/
def Tiny (L : ScaledModel v κ) (x : L.I → L.B) (d : ℝ) :=
  ∀ m, (L.lab m).av (x m) ≤ exp (-(d / L.b m))

variable {x : L.I → L.B} {d : ℝ}

theorem Tiny.safe (h : Tiny L x d) (hd : 0 < d) (m : L.I) :
    x m ∈ (L.lab m).O :=
  (L.lab m).mem_O_of_lt ((h m).trans_lt
    (exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos hd (L.b_pos m)))))

theorem Tiny.take (h : Tiny L x d) (hd : 0 < d) :
    ∃ u : ∀ k, L.R k, Attenuates L u d ∧
      ∀ᶠ k in L.U, x k.1 ∈ (L.lab k.1).S k.2 ∧ L.red k (x k.1) = u k := by
  let t (m : L.I) := d - d / (L.b m + 1)
  let w (m : L.I) := (L.lab m).lab.scl (t m / L.b m)
  let q (m : L.I) := x m / w m
  have h₁ (m) : 0 < t m := sub_pos.mpr
    (div_lt_self hd (lt_add_of_pos_left _ (L.b_pos m)))
  have h₂ (m) : t m < d :=
    sub_lt_self _ (div_pos hd (add_pos (L.b_pos m) one_pos))
  have h₃ : Tendsto t L.u (𝓝 d) := by
    simpa [t] using (tendsto_const_nhds (x:=d)).sub
      ((tendsto_const_nhds (x:=d)).div_atTop (tendsto_atTop_mono (fun i => (le_add_of_nonneg_right one_pos.le : L.b i ≤ L.b i + 1)) L.tendsto_b))
  have hw (m) : (L.lab m).av (w m) = exp (-(t m / L.b m)) := (L.lab m).lab.av_scl _
  have hw₀ (m) : w m ≠ 0 := (L.lab m).lab.scl_ne_zero _
  have hwO (m) : w m ∈ (L.lab m).O := by
    apply (L.lab m).mem_O_of_lt
    rw [hw,exp_lt_one_iff,neg_neg_iff_pos]
    exact div_pos (h₁ m) (L.b_pos m)
  have hqO (m) : q m ∈ (L.lab m).O := by
    apply (L.lab m).mem_O_of_lt
    unfold q
    rw [map_div₀, hw,div_lt_one (exp_pos _)]
    exact (h m).trans_lt (exp_lt_exp.mpr
      (neg_lt_neg (div_lt_div_of_pos_right (h₂ m) (L.b_pos m))))
  refine ⟨fun k => L.red k (q k.1) * L.red k (w k.1),
    ⟨fun k => L.red k (w k.1),fun k => L.red k (q k.1),?_,fun _ => rfl⟩,?_⟩
  · refine ⟨w,.of_forall (fun m => ⟨hwO m,hw₀ m⟩),.of_forall (fun _ => rfl),h₃.congr ?_⟩
    intro m
    rw [hw,Real.log_exp,neg_neg,mul_div_cancel₀ _ (L.b_pos m).ne']
  rw [L.eventually_iff]
  refine .of_forall fun m => ?_
  filter_upwards [(L.lab m).eventually_mem_S (hqO m), (L.lab m).eventually_mem_S (hwO m)]
    with k hk hl
  have he : q m * w m = x m := div_mul_cancel₀ _ (hw₀ m)
  refine ⟨he ▸ mul_mem hk hl,?_⟩
  change (L.lab m).red k (x m) = (L.lab m).red k (q m) * (L.lab m).red k (w m)
  rw [← (L.lab m).red_mul hk hl,he]

#print axioms Tiny.take
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
