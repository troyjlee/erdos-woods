import Three.Benelux

/-!
# Necessary conditions for an exception to the Benelux bound

These inequalities justify the two arithmetic pruning steps in a search.
They make no assertion about the execution of the search.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux

private theorem prod_odd {s : Finset ℕ}
    (h : ∀ p ∈ s, p.Prime ∧ p ≠ 2) : ¬2 ∣ ∏ p ∈ s, p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp, Nat.prime_two.dvd_mul]
    obtain ⟨pr, ne⟩ := h p (Finset.mem_insert_self _ _)
    exact not_or.mpr ⟨fun dv => ne ((Nat.dvd_prime pr).mp dv |>.resolve_left (by decide)).symm,
      ih fun q hq => h q (Finset.mem_insert_of_mem hq)⟩

theorem radical_odd (n : ℕ) : ¬2 ∣ oddRad n := by
  apply prod_odd
  intro p hp
  obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hp
  exact ⟨(Nat.mem_primeFactors.mp mem).1, ne⟩

private theorem fresh_odd (a b : ℕ) : ¬2 ∣ fresh a b := by
  apply prod_odd
  intro p hp
  obtain ⟨mem, h₀, h₁⟩ := Finset.mem_filter.mp hp
  refine ⟨(Nat.mem_primeFactors.mp mem).1, ?_⟩
  rintro rfl
  omega

private theorem radical_gcd {a b : ℕ} (same : a.primeFactors = b.primeFactors) :
    oddRad b ∣ Nat.gcd a b := by
  have h : ∀ n : ℕ, oddRad n ∣ n := fun n =>
    (Finset.prod_dvd_prod_of_subset _ _ id (Finset.erase_subset 2 n.primeFactors)).trans
      (Nat.prod_primeFactors_dvd n)
  have eq : oddRad a = oddRad b := by unfold oddRad; rw [same]
  exact Nat.dvd_gcd (eq ▸ h a) (h b)

/-- The two odd radicals, one factor of two and the new primes all divide
the gap jointly. -/
theorem search_dvd {a b : ℕ}
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors) :
    2 * (oddRad b * oddRad (b+1) * fresh a b) ∣ b-a := by
  have odd : ¬2 ∣ oddRad b * oddRad (b+1) * fresh a b := by
    simp only [Nat.prime_two.dvd_mul, radical_odd, fresh_odd, or_self, not_false_eq_true]
  apply (Nat.prime_two.coprime_iff_not_dvd.mpr odd).mul_dvd_of_dvd_of_dvd
  · by_cases hb : b = 0
    · simp [hb]
    by_cases even : 2 ∣ b
    · have h := Nat.dvd_of_mem_primeFactors (left.symm.subset
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even, hb⟩))
      exact Nat.dvd_sub even h
    · have h := Nat.dvd_of_mem_primeFactors (right.symm.subset
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by omega, by omega⟩))
      omega
  · exact (mul_dvd_mul (mul_dvd_mul (radical_gcd left) (radical_gcd right))
      (dvd_refl _)).trans (gap_dvd a b)

/-- For a violation, the smaller odd radical obeys a cube bound and
limits the odd radical of the other endpoint. -/
theorem search_bound {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (bad : min (oddRad b) (oddRad (b+1)) < fresh a b) :
    let r := min (oddRad b) (oddRad (b+1))
    let q := max (oddRad b) (oddRad (b+1))
    2*r^3 < b ∧ 2*r*(r+2)*q ≤ b-a := by
  intro r q
  have h₁ : ¬2 ∣ r := by
    rcases min_choice (oddRad b) (oddRad (b+1)) with h | h <;>
      rw [show r = _ from h] <;> exact radical_odd _
  have h₂ := fresh_odd a b
  have step : r+2 ≤ fresh a b := by change r < _ at bad; omega
  have eq : r*q = oddRad b * oddRad (b+1) := min_mul_max _ _
  have cost : 2*r*(r+2)*q ≤ b-a := by
    calc
      _ ≤ 2*r*fresh a b*q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ step)
      _ = 2*(r*q*fresh a b) := by ac_rfl
      _ ≤ b-a := by rw [eq]; exact Nat.le_of_dvd (by omega) (search_dvd left right)
  refine ⟨?_, cost⟩
  have h : r ≤ q := le_trans (min_le_left _ _) (le_max_left _ _)
  calc
    2*r^3 = 2*r*r*r := by rw [pow_succ, pow_two]; ac_rfl
    _ ≤ 2*r*(r+2)*q := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) h
    _ < b := by omega

#print axioms search_bound
end ErdosWoods.Three.Benelux
