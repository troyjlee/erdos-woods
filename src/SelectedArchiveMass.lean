import SelectedArchiveGrid

/-!
# The denominator mass of one logarithmic mesh segment

Only the ordinary prime number theorem enters here. At a fixed place,
the separate Galois labels will be handled by rotating the current symbols.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Archive
open OAI.NumberTheory.Beal NeutralSubstitution Real Filter Finset
open scoped Topology Classical
variable {ε κ t : ℝ} {n : ℕ} {I D : Band}

private theorem slack (I : Band) (hε : 0 < ε) :
    ∀ᶠ g : ℝ in 𝓝 0, g < I.len ∧
      (1-ε)*I.width < (1/I.lo - exp g/I.hi)/(1+g) := by
  have hc : ContinuousAt (fun g : ℝ => (1/I.lo - exp g/I.hi)/(1+g)) 0 := by
    fun_prop (disch:=norm_num)
  exact (eventually_lt_nhds I.len_pos).and (hc.eventually (lt_mem_nhds <| by
    dsimp
    rw [exp_zero,add_zero,div_one]
    exact mul_lt_of_lt_one_left I.width_pos (by linarith)))

theorem segment_mass (h : PrimeEstimate.Result) (I : Band)
    (hε : 0 < ε) : ∀ᶠ g : ℝ in 𝓝 0, ∀ hg : 0 < g,
      ∀ᶠ t : ℝ in atTop,
        g*((1-ε)*I.width) ≤
          denLog I (logBand hg t) * (logBand hg t).width := by
  filter_upwards [slack I hε] with g hg'
  intro hg
  have ho : 0 < 1+g := by positivity
  have hden := (denLog_limit h I hg hg'.1).eventually_const_le
    ((lt_div_iff₀ ho).mp hg'.2)
  filter_upwards [hden] with u hu
  have hn : 0 ≤ denLog I (logBand hg u) := sum_nonneg fun p _ => (prime_log_pos p).le
  calc
    _ ≤ g*(denLog I (logBand hg u) / exp u / (1+g)) :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀ ho).mpr hu) hg.le
    _ = denLog I (logBand hg u) * (1/exp u - 1 / ((1+g)*exp u)) := by
      field_simp
      ring
    _ ≤ _ := by
      rw [Band.width,logBand_lo,logBand_hi]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left
        (one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_right (by rw [add_comm]; exact add_one_le_exp g) (exp_pos u).le)) _) hn

#print axioms segment_mass
end ErdosWoods.Comparison.Orders.Tree.Archive
