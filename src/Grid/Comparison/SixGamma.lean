module

public import Grid.Comparison.SixExpansion
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Gamma correction in the archimedean fee

Use the lower sequence H_n − log(n+1) at n = 10000. Dividing with
a fixed denominator keeps the certificate entirely in small integers.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral
open Real Finset

def hsum (n : ℕ) : ℕ := ((List.range n).map fun i => factor / (i+1)).sum

theorem hsum_lower (n : ℕ) : (hsum n:ℝ)/factor ≤ harmonic n := by
  unfold hsum harmonic
  rw [list_range_sum,Nat.cast_sum,div_eq_mul_inv,Finset.sum_mul]
  push_cast
  apply sum_le_sum
  intro i _
  rw [← div_eq_mul_inv,div_le_iff₀ factor_pos,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self factor (i+1)

noncomputable def gammaFee := eulerMascheroniConstant + log (2*π)
def gammaLo : ℚ := 2415/1000

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem gamma_test :
    gammaLo ≤ (hsum 10000:ℚ)/factor - Directed.hi 10001 + Directed.lo (628318/100000) := by
  decide +kernel

theorem gamma_strict : (gammaLo:ℝ) < gammaFee := by
  have ht := (Rat.cast_le (K:=ℝ)).mpr gamma_test
  have lo := (Directed.bounds (628318/100000)).1
  have hi := (Directed.bounds 10001).2
  push_cast at ht lo hi
  have hpi : (628318:ℝ)/100000 ≤ 2*π := by linarith [pi_gt_d6]
  have hl := lo.trans (log_le_log (by norm_num) hpi)
  have seq := eulerMascheroniSeq_lt_eulerMascheroniConstant 10000
  rw [eulerMascheroniSeq,Nat.cast_ofNat,show (10000:ℝ)+1 = 10001 by norm_num] at seq
  unfold gammaFee
  linarith only [ht,hsum_lower 10000,hi,hl,seq]

theorem gamma_lower : (gammaLo:ℝ) ≤ gammaFee := gamma_strict.le

#print axioms gamma_lower
end ErdosWoods.Comparison.Four.Spectral
