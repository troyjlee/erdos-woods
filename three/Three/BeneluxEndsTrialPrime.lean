import Three.BeneluxEndsTrial

/-! # Soundness of the bounded divisor and multiplicity tests -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Ten

/-- If no smaller candidate can divide n, scanning until the least prime
factor is reached suffices. At a prime the fallback n also suffices. -/
theorem trial_eq_minFac {n d k : ℕ} (start : 2≤d) (low : d≤n.minFac)
    (reach : n.minFac<d+k ∨ n.Prime) : trial n d k = n.minFac := by
  induction k generalizing d with
  | zero =>
    rw [trial]
    exact (reach.resolve_left (by omega)).minFac_eq.symm
  | succ k ih =>
    simp only [trial,beq_iff_eq]
    split
    · rename_i hit
      exact low.antisymm (Nat.minFac_le_of_dvd start (Nat.dvd_of_mod_eq_zero hit))
    · rename_i skip
      have ne : d≠n.minFac := by
        rintro rfl
        exact skip (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
      exact ih (d:=d+1) (by omega) (by omega) (reach.imp_left (by omega))

theorem trial_prime {n : ℕ} (lo : 1<n) (hi : n≤32000) : (trial n 2 178).Prime := by
  have hp := Nat.minFac_prime lo.ne'
  have stop : n.minFac < 2+178 ∨ n.Prime := by
    by_cases h : n.Prime
    · exact .inr h
    left
    by_contra bad
    have a := Nat.minFac_sq_le_self (by omega : 0<n) h
    have b := Nat.pow_le_pow_left (le_of_not_gt bad) 2
    omega
  rw [trial_eq_minFac (by decide) hp.two_le stop]
  exact hp

/-- This holds even at zero and when the supplied cutoff truncates a
larger multiplicity. -/
theorem times_dvd (n p k : ℕ) : p^(times n p k) ∣ n := by
  induction k generalizing n with
  | zero => simp [times]
  | succ k ih =>
    simp only [times,beq_iff_eq]
    split
    · rename_i hit
      rw [pow_succ]
      have h := mul_dvd_mul (ih (n/p)) (dvd_refl p)
      rwa [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hit)] at h
    · simp

#print axioms trial_prime
#print axioms times_dvd
end ErdosWoods.Three.Benelux.Dividing.Ends.Ten
