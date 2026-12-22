module

public import Grid.Comparison.FourHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer certificates for logarithms and margins

To prove m / 10^5 < log L, bound exp(m / (1024 * 10^5)) by v / 10^10,
then take the 1024th power. The Taylor polynomial with its upper error is
checked by natural number arithmetic. This file is independent of the
search data and the spectral estimates.
-/

@[expose] public noncomputable section
namespace ErdosWoods.Comparison.Four

open Finset Real
set_option exponentiation.threshold 4096
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

structure LogCertificate where
  m : ℕ
  v : ℕ

namespace LogCertificate

/-- The denominator after clearing the terms of Real.exp_bound' at n = 12. -/
def denominator : ℕ := 12 * Nat.factorial 12 * 102400000^12

/-- The final summand pays for the remainder of the exponential series. -/
def numerator (x : ℕ) : ℕ :=
  12 * (∑ i ∈ range 12, (Nat.factorial 12 / Nat.factorial i) *
    x^i * 102400000^(12-i)) + 13*x^12

private theorem arithmetic (m : ℕ) :
    let x := (m : ℝ)/102400000
    ((∑ i ∈ range 12, x^i / i.factorial) + x^12 * (12+1) / (↑(Nat.factorial 12) * 12))
      * denominator = (numerator m : ℝ) := by
  dsimp only
  unfold denominator numerator
  simp only [sum_range_succ, range_zero, sum_empty]
  norm_num
  ring

variable (c : LogCertificate)

def Accepted (L : ℕ) : Prop :=
  c.m ≤ 102400000 ∧ numerator c.m * 10000000000 ≤ c.v * denominator ∧
    c.v^1024 < L * (10000000000:ℕ)^1024

instance (L : ℕ) : Decidable (c.Accepted L) := by
  unfold Accepted
  infer_instance

variable {c} {L : ℕ}

theorem lower (h : c.Accepted L) (hL : 0 < L) : (c.m:ℝ)/100000 < log (L:ℝ) := by
  let x := (c.m:ℝ)/102400000
  have h1 : x ≤ 1 := by
    unfold x
    rw [div_le_iff₀ (by norm_num), one_mul]
    exact_mod_cast h.1
  have h2 : (numerator c.m:ℝ) * 10000000000 ≤ c.v * (denominator:ℝ) := by
    exact_mod_cast h.2.1
  have hb : exp x ≤ (c.v:ℝ)/10000000000 := by
    refine (Real.exp_bound' (by unfold x; positivity) h1 (n := 12) (by decide)).trans ?_
    have d : (0:ℝ) < denominator := by
      exact_mod_cast (by decide +kernel : 0 < denominator)
    apply le_of_mul_le_mul_right _ d
    rw [show ((∑ i ∈ range 12, x^i / (i.factorial:ℝ)) +
      x^12 * (↑(12:ℕ)+1) / (↑(Nat.factorial 12) * ↑(12:ℕ))) * denominator =
        (numerator c.m:ℝ) from by simpa [x] using arithmetic c.m]
    linarith only [h2]
  rw [Real.lt_log_iff_exp_lt (by exact_mod_cast hL)]
  rw [show (c.m:ℝ)/100000 = ↑(1024:ℕ)*x by unfold x; norm_num; ring, Real.exp_nat_mul]
  refine (pow_le_pow_left₀ (exp_pos _).le hb 1024).trans_lt ?_
  rw [div_pow, div_lt_iff₀ (by positivity)]
  exact_mod_cast h.2.2

end LogCertificate

namespace Profile
variable (P : Profile)

/-- Cross-multiplied margin at exponent (k+1)/k. -/
def Cleared (k m : ℕ) : Prop :=
  k * 100000 * P.fee + (k*max P.outer P.inner + (k+1)*P.rate)*m <
    k * (P.height + 2*P.outer + 2*P.inner)*m

instance (k m : ℕ) : Decidable (P.Cleared k m) := by
  unfold Cleared
  infer_instance

variable {P} {k L : ℕ} {c : LogCertificate}

theorem good_of_certificate (h : P.Cleared k c.m) (hc : c.Accepted L)
    (hL : 0 < L) : P.Good k L := by
  have a : (k:ℝ)*100000*P.fee + (k*max (P.outer:ℝ) P.inner + ((k:ℝ)+1)*P.rate)*c.m <
      k * ((P.height:ℝ) + 2*P.outer + 2*P.inner)*c.m := by
    unfold Cleared at h
    exact_mod_cast h
  have hf : (k:ℝ)*P.fee < P.slope k * ((c.m:ℝ)/100000) := by
    norm_num [slope, weight, peak, sum_range_succ]
    linarith only [a]
  have hs : 0 < P.slope k := by
    by_contra! hbad
    exact (not_lt_of_ge ((mul_nonpos_of_nonpos_of_nonneg hbad (by positivity)).trans
      (by positivity))) hf
  exact ⟨hs, hf.trans (mul_lt_mul_of_pos_left (LogCertificate.lower hc hL) hs)⟩

end Profile
end ErdosWoods.Comparison.Four
