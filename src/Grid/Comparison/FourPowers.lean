module

public import Grid.Comparison.Truncation

/-!
# High powers in four consecutive terms

A prime power of exponent at least three can occur at only one of the four
positions. We use that position to relate the product of the extracted
roots to the truncated product used in the search.
-/

@[expose] public section

namespace ErdosWoods.Comparison.Four

/-- Collect the powers of each prime separately from each term. -/
def powers (f : ℕ → ℕ) (y : ℕ) : ℕ :=
  ∏ i ∈ Finset.range 4, ∏ p ∈ (block y).primeFactors, p ^ f ((y + i).factorization p)

/-- Product of the largest `g`th-power roots extracted from the four entries. -/
def roots (g y : ℕ) : ℕ := powers (· / g) y

theorem powers_pos (f : ℕ → ℕ) (y : ℕ) : 0 < powers f y :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ hp =>
    pow_pos (Nat.mem_primeFactors.mp hp).1.pos _

theorem term_dvd_block {i : ℕ} (y : ℕ) (hi : i < 4) : y + i ∣ block y := by
  have h := Finset.dvd_prod_of_mem (fun j => y + j) (Finset.mem_range.mpr hi)
  simpa only [block, Finset.prod_range_succ, Finset.prod_range_zero, Nat.add_zero, one_mul] using h

theorem powers_factorization {p y : ℕ} (hp : p.Prime) (hy : 0 < y)
    {f : ℕ → ℕ} (hf : f 0 = 0) :
    (powers f y).factorization p = ∑ i ∈ Finset.range 4, f ((y + i).factorization p) := by
  have pos (i : ℕ) (q : ℕ) (hq : q ∈ (block y).primeFactors) :
      q ^ f ((y + i).factorization q) ≠ 0 :=
    pow_ne_zero _ (Nat.mem_primeFactors.mp hq).1.ne_zero
  unfold powers
  rw [Nat.factorization_prod_apply (fun i _ => Finset.prod_ne_zero_iff.mpr (pos i))]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.factorization_prod_apply (pos i), Finset.sum_eq_single p, Nat.factorization_pow_self hp]
  · intro q hq hne
    rw [(Nat.mem_primeFactors.mp hq).1.factorization_pow, Finsupp.single_eq_of_ne hne.symm]
  · intro h
    have no : ¬ p ∣ y + i := fun hd => h (Nat.mem_primeFactors.mpr
      ⟨hp, hd.trans (term_dvd_block y (Finset.mem_range.mp hi)), by unfold block; positivity⟩)
    rw [Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd no, hf]

theorem unique_site {p g y i j : ℕ} (hp : p.Prime) (hg : 3 ≤ g)
    (hi : i < 4) (hj : j < 4) (di : p^g ∣ y + i) (dj : p^g ∣ y + j) : i = j := by
  have lower : 8 ≤ p^g := le_trans (Nat.pow_le_pow_left hp.two_le 3) (Nat.pow_le_pow_right hp.pos hg)
  rcases lt_trichotomy i j with lt | eq | gt
  · have := Nat.le_of_dvd (by omega : 0 < y + j - (y + i)) (Nat.dvd_sub dj di)
    omega
  · exact eq
  · have := Nat.le_of_dvd (by omega : 0 < y + i - (y + j)) (Nat.dvd_sub di dj)
    omega

theorem powers_at_site {p g y i : ℕ} (hp : p.Prime) (hg : 3 ≤ g) (hy : 0 < y)
    (hi : i < 4) (di : p ^ g ∣ y + i)
    {f : ℕ → ℕ} (hf : ∀ n, n < g → f n = 0) :
    (powers f y).factorization p = f ((y + i).factorization p) := by
  rw [powers_factorization hp hy (hf 0 (by omega)), Finset.sum_eq_single_of_mem i
    (Finset.mem_range.mpr hi)]
  intro j hj hne
  apply hf
  exact lt_of_not_ge fun h => hne (unique_site hp hg (Finset.mem_range.mp hj) hi
    ((hp.pow_dvd_iff_le_factorization (by omega)).mpr h) di)

theorem high_dvd_roots {p g y i : ℕ} (hp : p.Prime) (hg : 3 ≤ g) (hy : 0 < y)
    (hi : i < 4) (di : p ^ g ∣ y + i) : p ∣ roots g y := by
  refine (hp.dvd_iff_one_le_factorization (powers_pos (· / g) y).ne').mpr ?_
  rw [powers_at_site hp hg hy hi di (fun _ hn => Nat.div_eq_of_lt hn)]
  apply (Nat.le_div_iff_mul_le (by omega : 0 < g)).mpr
  rw [one_mul]
  exact (hp.pow_dvd_iff_le_factorization (by omega)).mp di

theorem roots_site {p g y : ℕ} (hp : p.Prime) (hg : 3 ≤ g) (hy : 0 < y)
    (hd : p ∣ roots g y) :
    ∃ i < 4, p ^ (g * (roots g y).factorization p) ∣ y + i := by
  have pos := hp.factorization_pos_of_dvd (powers_pos (· / g) y).ne' hd
  rw [powers_factorization hp hy (Nat.zero_div g)] at pos
  obtain ⟨i, hi, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero pos.ne'
  have di : p ^ g ∣ y + i := by
    apply (hp.pow_dvd_iff_le_factorization (by omega)).mpr
    exact le_of_not_gt fun hlt => h (Nat.div_eq_of_lt hlt)
  refine ⟨i, Finset.mem_range.mp hi, (hp.pow_dvd_iff_le_factorization (by omega)).mpr ?_⟩
  unfold roots
  rw [powers_at_site hp hg hy (Finset.mem_range.mp hi) di (fun _ hn => Nat.div_eq_of_lt hn),
    Nat.mul_comm]
  exact Nat.div_mul_le_self _ _

theorem truncation_dvd_roots_pow {g : ℕ} (hg : 3 ≤ g) (y : ℕ) : D (g - 1) y ∣ roots g y ^ g := by
  unfold D roots powers
  rw [← Finset.prod_pow]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  rw [← Finset.prod_pow]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun p _ => ?_
  rw [← Nat.pow_mul]
  apply Nat.pow_dvd_pow
  rw [Nat.mul_comm]
  change (y+i).factorization p - (g - 1) ≤ g * ((y+i).factorization p / g)
  have := Nat.mod_add_div ((y+i).factorization p) g
  have := Nat.mod_lt ((y+i).factorization p) (by omega : 0 < g)
  omega

/-- In fact the extracted power exceeds the end of the block. If it equalled
one term, divisibility would force it to equal the truncated product. But
at that very term truncation removes copies of every prime of the root. -/
theorem roots_pow_gt {y g : ℕ} (hy : 7 ≤ y) (hg : 3 ≤ g) (hd : y < D (g - 1) y) :
    y + 3 < roots g y ^ g := by
  have hpos : 0 < roots g y := powers_pos (· / g) y
  have d := truncation_dvd_roots_pow hg y
  have gt := hd.trans_le (Nat.le_of_dvd (pow_pos hpos _) d)
  by_contra! le
  let i := roots g y ^ g - y
  have hi : i < 4 := by unfold i; omega
  have eq : roots g y ^ g = y + i := by unfold i; omega
  have deq : D (g - 1) y = y + i := by
    rw [← eq]
    obtain ⟨k, hk⟩ := d
    rcases lt_trichotomy k 1 with lt | one | large
    · rw [show k = 0 by omega, mul_zero] at hk
      omega
    · rw [one, mul_one] at hk
      exact hk.symm
    · have := Nat.mul_le_mul_left (D (g - 1) y) large
      omega
  obtain ⟨p, hp, hr⟩ := Nat.exists_prime_and_dvd (show roots g y ≠ 1 by
    intro h
    rw [h, one_pow] at gt
    omega)
  have di : p ^ g ∣ y + i := eq ▸ pow_dvd_pow_of_dvd hr g
  have hv : (D (g - 1) y).factorization p = (y + i).factorization p - (g - 1) :=
    powers_at_site (f := fun n => n - (g - 1)) hp hg (by omega) hi di
      (fun _ hn => by omega)
  rw [deq] at hv
  have := (hp.pow_dvd_iff_le_factorization (by omega)).mp di
  omega

end ErdosWoods.Comparison.Four
