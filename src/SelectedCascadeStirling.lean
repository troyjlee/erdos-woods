import OAI.NumberTheory.Beal.PowerPrice.Penalty
import SelectedCascadeTaylor
/-! An elementary logarithmic factorial bound and the exact compensating Cauchy radius. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix

namespace Hermite
open MvPolynomial
variable {D R S : Type} [Fintype D] [CommRing R] [CommRing S]

open PowerPrice

theorem factorial (k : ℕ) :
    log (k.factorial:ℝ) ≤ (k+1:ℝ) * log k - k + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k = 0
    · subst k; simp
    have hu : (0:ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hp := log_le_sub_one_of_pos (show 0 < (k:ℝ) / (k+1:ℝ) by positivity)
    rw [log_div hu.ne' (by positivity)] at hp
    have hp' : ((k:ℝ)+1) * (log k - log (k+1:ℝ)) ≤ -1 := by
      apply (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (k:ℝ)+1)).trans_eq
      field_simp
      ring
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,log_mul
      (by positivity) (by positivity)]
    linarith

def radius (m b : ℝ) (k : ℕ) := √(k * (b*m))

theorem rad_sq {m b : ℝ} (hm : 0 ≤ m) (hb : 0 ≤ b) (k : ℕ) :
    radius m b k ^ 2 = k * (b*m) := by
  exact sq_sqrt (by positivity : (0:ℝ) ≤ k * (b*m))

theorem absorb {m b : ℝ} (hm : 0 < m) (hb : 1 ≤ b) {L : ℝ} (hL : 1 ≤ L)
    {k : ℕ} (hk : (k:ℝ) ≤ L) :
    (k.factorial : ℝ) * exp (-b * pen m b k) * exp (k / 2:ℝ) ≤
    exp (1+log L) * radius m b k ^ k := by
  have hb' : 0 < b := lt_of_lt_of_le zero_lt_one hb

  by_cases he : k = 0
  · subst k
    simp only [Nat.factorial_zero,Nat.cast_one,pen_zero,mul_zero,exp_zero,
      Nat.cast_zero,zero_div,mul_one,pow_zero,one_le_exp_iff]
    linarith [log_nonneg hL]
  have hkp : (0:ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero he)
  have ha : log k ≤ log L := log_le_log hkp hk
  have hp : -b * pen m b k ≤ -(k:ℝ)/2*(log k-log (b*m)-1) := by
    rw [pen]
    have hm := mul_le_mul_of_nonpos_left (le_max_right 0 (log k-log (b*m)-1))
      (by linarith : -(k:ℝ)/2 ≤ 0)
    refine le_trans (le_of_eq ?_) hm
    field_simp
  unfold radius
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_sqrt (by positivity),log_mul
      hkp.ne' (by positivity),log_exp,log_exp,log_exp]
  linarith [factorial k]

#print axioms absorb
end Hermite
end ErdosWoods.Comparison.Orders.Cascade
