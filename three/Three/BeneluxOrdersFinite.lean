import Three.BeneluxOrdersCompare
import Three.BeneluxUpperForm

/-!
# Finite upper test with nonincreasing 2-adic order in the first column

A small upper form always bounds n in terms of k by the size of W/Z.
If the smaller first entry is even and its 2-adic order does not increase,
the factor 2^k divides the nonzero upper form, bounding k as well.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace ErdosWoods.Three.Benelux.Reduced.Orders

variable {a b n k T : ℕ}

theorem upper_ratio (lt : a < b) (small : (upper_form a b n k).natAbs ≤ T) :
    1 ≤ ((T:ℝ)+1) * raw (a+1) (b+1) n k := by
  let p : ℝ := (den a b n k:ℝ) * den (a+1) (b+1) n k
  let u := raw a b n k
  let w := raw (a+1) (b+1) n k
  have hb : 0 < b := by omega
  have hu : 0 ≤ u := by unfold u raw; positivity
  have hw : u < w := raw_lt lt
  have pp : 0 < p := mul_pos (by exact_mod_cast den_pos hb)
    (by exact_mod_cast den_pos (Nat.succ_pos b))
  have wp : 1 ≤ w*p := by
    unfold w p
    rw [mul_comm (den a b n k:ℝ),←mul_assoc,raw_mul (Nat.succ_pos b)]
    exact_mod_cast (show 0 < low ((a+1)^(n+(k+1))) ((b+1)^n) * den a b n k from
      Nat.mul_pos (low_pos (by positivity)) (den_pos hb))
  have hs : |(upper_form a b n k : ℝ)| ≤ T := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast small
  rw [upper_eq hb] at hs
  change |p * (u - 2^k*w + (-2)^k)| ≤ (T:ℝ) at hs
  have s : p*(1-w) ≤ T := by
    have e := one_le_pow₀ (n:=k) (show (1:ℝ) ≤ 2 by norm_num)
    rcases Nat.even_or_odd k with r|r
    · rw [r.neg_pow] at hs
      by_cases z : 1 ≤ w
      · exact (mul_nonpos_of_nonneg_of_nonpos pp.le (by linarith)).trans (by positivity)
      have f : 1-w ≤ u-2^k*w+2^k := by
        linarith only [hu,mul_le_mul_of_nonneg_right e (sub_nonneg.mpr (le_of_not_ge z))]
      exact (mul_le_mul_of_nonneg_left f pp.le).trans (abs_le.mp hs).2
    · rw [r.neg_pow] at hs
      have f : 1-w ≤ -(u-2^k*w + -(2^k)) := by
        linarith only [hw,hu,e,mul_le_mul_of_nonneg_right e (hu.trans hw.le)]
      have g := mul_le_mul_of_nonneg_left f pp.le
      linarith only [g,(abs_le.mp hs).1]
  apply le_of_mul_le_mul_right _ pp
  linarith only [s,mul_le_mul_of_nonneg_left wp (Nat.cast_nonneg (α:=ℝ) T)]

private theorem log_bits (a : ℕ) : Real.log ((a:ℝ)+1) < ((a+1).log2:ℝ)+1 := by
  have h : (a:ℝ)+1 < 2^((a+1).log2+1) := by exact_mod_cast Nat.lt_log2_self
  have f := Real.log_lt_log (by positivity) h
  rw [Real.log_pow] at f
  push_cast at f
  exact f.trans_le (mul_le_of_le_one_right (by positivity)
    (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]))

theorem ratio_n (lt : a < b)
    (bound : 1 ≤ ((T:ℝ)+1) * raw (a+1) (b+1) n k) :
    n * (b-a) < (b+1) * (((T+1).log2+1) + (k+1)*((a+1).log2+1)) := by
  have f := Real.log_nonneg bound
  unfold raw at f
  push_cast at f
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow,Real.log_pow] at f
  push_cast at f
  have g := Real.log_le_sub_one_of_pos (show (0:ℝ) < ((a:ℝ)+1)/(b+1) by positivity)
  have h : (n:ℝ) * (1 - ((a:ℝ)+1)/(b+1)) <
      (((T+1).log2:ℝ)+1) + (k+1)*(((a+1).log2:ℝ)+1) := by
    linarith only [f,log_bits T,
      mul_le_mul_of_nonneg_left (log_bits a).le (by positivity : (0:ℝ) ≤ k+1),
      mul_le_mul_of_nonneg_left g (by positivity : (0:ℝ) ≤ n)]
  have e : (n:ℝ) * (b-a:ℝ) < (b+1) *
      ((((T+1).log2:ℝ)+1) + (k+1)*(((a+1).log2:ℝ)+1)) := by
    field_simp at h
    linarith only [h]
  rw [←Nat.cast_sub lt.le] at e
  exact_mod_cast e

/-- The first order is bounded for each choice of second order, for all pairs. -/
theorem upper_n (lt : a < b) (small : (upper_form a b n k).natAbs ≤ T) :
    n * (b-a) < (b+1) * (((T+1).log2+1) + (k+1)*((a+1).log2+1)) :=
  ratio_n lt (upper_ratio lt small)

private theorem val_lt (ha : 0 < a) (even : 2 ∣ a)
    (dec : b.factorization 2 ≤ a.factorization 2) (n k : ℕ) :
    (b^n).factorization 2 + (k+1) ≤ (a^(n+(k+1))).factorization 2 := by
  rw [Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,Finsupp.smul_apply,
    smul_eq_mul,smul_eq_mul,add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left n dec)
    (Nat.le_mul_of_pos_right _ (Nat.prime_two.factorization_pos_of_dvd ha.ne' even))

theorem upper_two (ha : 1 < a) (lt : a < b) (even : 2 ∣ a)
    (dec : b.factorization 2 ≤ a.factorization 2) (pos : 0 < n+k) :
    2^k ≤ (upper_form a b n k).natAbs := by
  have ap : 0 < a := by omega
  have bp : 0 < b := by omega
  have step := val_lt ap even dec n k
  have ne : upper_form a b n k ≠ 0 := by
    intro e
    rw [upper_zero_eq ha lt pos e] at step
    omega
  have dvd : 2^k ∣ low (a^(n+(k+1))) (b^n) := by
    rw [Nat.prime_two.pow_dvd_iff_le_factorization (low_pos (by positivity)).ne']
    unfold low
    rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),
      Nat.factorization_gcd (pow_pos ap _).ne' (pow_pos bp _).ne',
      Finsupp.tsub_apply,Finsupp.inf_apply]
    omega
  apply Nat.le_of_dvd (Int.natAbs_pos.mpr ne)
  rw [← Int.natCast_dvd]
  unfold upper_form
  push_cast
  refine dvd_add (dvd_sub (dvd_mul_of_dvd_left ?_ _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _))
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ?_ _) _)
  · exact_mod_cast dvd
  rw [neg_pow]
  exact dvd_mul_left _ _

/-- Finite upper test when 2 divides a and its valuation does not grow. -/
theorem upper_search (ha : 1 < a) (lt : a < b) (even : 2 ∣ a)
    (dec : b.factorization 2 ≤ a.factorization 2) (T : ℕ) :
    (∃ n k, 0 < n+k ∧ (upper_form a b n k).natAbs ≤ T) ↔
      ∃ n k, 0 < n+k ∧ 2^k ≤ T ∧
        n * (b-a) < (b+1) * (((T+1).log2+1) + (k+1)*((a+1).log2+1)) ∧
        (upper_form a b n k).natAbs ≤ T := by
  constructor
  · rintro ⟨n,k,h,s⟩
    exact ⟨n,k,h,(upper_two ha lt even dec h).trans s,upper_n lt s,s⟩
  · rintro ⟨n,k,h,_,_,s⟩
    exact ⟨n,k,h,s⟩

#print axioms upper_n
#print axioms upper_search
end ErdosWoods.Three.Benelux.Reduced.Orders
