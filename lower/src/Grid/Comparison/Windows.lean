module

public import ErdosWoods.Basic

/-!
# Two formulations of separation by prime factors

`Separates` compares positive starting points. For any window of length at least
two, allowing a starting point of zero gives an equivalent statement. The last
section also records how a lower bound on the radical of the full product gives
a sufficient condition for either formulation.
-/

@[expose] public section

namespace ErdosWoods.Comparison

/-- The entry at offset one distinguishes zero from every positive start. -/
theorem eq_zero_of_match_zero {k y : ℕ} (hk : 2 ≤ k)
    (h : ∀ i < k, (0 + i).primeFactors = (y + i).primeFactors) : y = 0 := by
  have he : (y + 1).primeFactors = ∅ := by
    simpa using (h 1 hk).symm
  have := Nat.primeFactors_eq_empty.mp he
  omega

theorem all_starts_iff_separates {k : ℕ} (hk : 2 ≤ k) :
    (∀ x y : ℕ, (∀ i < k, (x + i).primeFactors = (y + i).primeFactors) → x = y) ↔
      Separates k := by
  refine ⟨fun h x y _ _ => h x y, ?_⟩
  intro h x y hxy
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · exact (eq_zero_of_match_zero hk hxy).symm
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · exact eq_zero_of_match_zero hk fun i hi => (hxy i hi).symm
  exact h x y hx hy hxy

/-- The five-entry statement, as a proposition about arbitrary naturals. -/
theorem five_iff_separates :
    (∀ x y : ℕ, (∀ i < 5, (x + i).primeFactors = (y + i).primeFactors) → x = y) ↔
      Separates 5 :=
  all_starts_iff_separates (by decide)

/-- Matching longer windows match on their initial segment. -/
theorem separates_of_le {k l : ℕ} (h : Separates k) (hkl : k ≤ l) : Separates l := by
  intro x y hx hy hxy
  exact h x y hx hy fun i hi => hxy i (lt_of_lt_of_le hi hkl)

theorem separates_of_five {k : ℕ}
    (h : ∀ x y : ℕ, (∀ i < 5, (x + i).primeFactors = (y + i).primeFactors) → x = y)
    (hk : 5 ≤ k) : Separates k :=
  separates_of_le (five_iff_separates.mp h) hk

/-- A positive block is supported on a divisor exactly when its radical divides it. -/
theorem supported_iff_rad_dvd {k n d : ℕ} (hn : 0 < n) :
    Supported k n d ↔ rad (∏ i ∈ Finset.range k, (n + i)) ∣ d := by
  constructor
  · intro h
    refine Finset.prod_primes_dvd _ (fun p hp => (Nat.mem_primeFactors.mp hp).1.prime) ?_
    intro p hp
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    exact h i (Finset.mem_range.mp hi) p hp hpi
  · intro h i hi p hp hpi
    have hprod : p ∣ ∏ i ∈ Finset.range k, (n + i) :=
      hpi.trans (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi))
    have hpos : 0 < ∏ i ∈ Finset.range k, (n + i) :=
      Finset.prod_pos fun _ _ => Nat.add_pos_left hn _
    exact dvd_trans (Finset.dvd_prod_of_mem id
      (Nat.mem_primeFactors.mpr ⟨hp, hprod, hpos.ne'⟩)) h

/-- The radical of the block is its least positive support. -/
theorem noSmallSupport_iff_rad_bound {k : ℕ} :
    NoSmallSupport k ↔ ∀ n : ℕ, 0 < n → n ≤ rad (∏ i ∈ Finset.range k, (n + i)) := by
  constructor
  · intro h n hn
    exact le_of_not_gt fun hlt => h n _ (pos_rad _) hlt
      ((supported_iff_rad_dvd hn).mpr dvd_rfl)
  · intro h n d hd hdn hs
    have hn := hd.trans hdn
    exact (not_lt_of_ge ((h n hn).trans
      (Nat.le_of_dvd hd ((supported_iff_rad_dvd hn).mp hs)))) hdn

theorem separates_of_rad_bound {k : ℕ}
    (h : ∀ n : ℕ, 0 < n → n ≤ rad (∏ i ∈ Finset.range k, (n + i))) : Separates k :=
  separates_of_noSmallSupport (noSmallSupport_iff_rad_bound.mpr h)

end ErdosWoods.Comparison
