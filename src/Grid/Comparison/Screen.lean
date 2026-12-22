module

public import Grid.Comparison.Four

/-!
# A least-radical screen for four consecutive integers

Choose one of the four entries whose radical is least. Repetition of a
prime across entries costs at most a factor six. Consequently a test
against just the least radical suffices unless it is below 45200.
-/

@[expose] public section

namespace ErdosWoods.Comparison.Four.Screen

set_option exponentiation.threshold 1000

def cap : ℕ := 25729 ^ 4

def product (y : ℕ) : ℕ := rad y * rad (y+1) * rad (y+2) * rad (y+3)

private theorem consecutive {n : ℕ} (hn : 0 < n) :
    rad n * rad (n+1) = rad (n*(n+1)) := by
  unfold rad
  rw [Nat.primeFactors_mul hn.ne' (Nat.succ_ne_zero _), Finset.prod_union]
  rw [Finset.disjoint_left]
  intro p ha hb
  have hp := (Nat.prime_of_mem_primeFactors ha).two_le
  have := Nat.le_of_dvd (by omega : 0 < n+1-n)
    (Nat.dvd_sub (Nat.dvd_of_mem_primeFactors hb) (Nat.dvd_of_mem_primeFactors ha))
  omega

theorem product_le {y : ℕ} (hy : 0 < y) : product y ≤ 6 * blockRad y := by
  have sub : (y*(y+1)).primeFactors ∩ ((y+2)*(y+3)).primeFactors ⊆ {2, 3} := by
    intro p h
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp h
    obtain ⟨hp,da,_⟩ := Nat.mem_primeFactors.mp ha
    have db := Nat.dvd_of_mem_primeFactors hb
    have small {a b : ℕ} (a' : p ∣ a) (b' : p ∣ b)
        (ab : a < b) (ba : b ≤ a+3) : p ∈ ({2,3} : Finset ℕ) := by
      have := Nat.le_of_dvd (by omega : 0 < b-a) (Nat.dvd_sub b' a')
      have := hp.two_le
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    rcases hp.dvd_mul.mp da with h|h <;> rcases hp.dvd_mul.mp db with k|k <;>
      exact small h k (by omega) (by omega)
  have bound := Nat.le_of_dvd (by decide : 0 < ({2, 3} : Finset ℕ).prod id)
    (Finset.prod_dvd_prod_of_subset _ _ id sub)
  rw [product, Nat.mul_assoc _ (rad (y+2)), consecutive hy, consecutive (by omega : 0 < y+2),
    blockRad, Nat.mul_assoc _ (y+2), Nat.mul_comm 6]
  unfold rad
  rw [Nat.primeFactors_mul (by positivity : y*(y+1) ≠ 0)
    (by positivity : (y+2)*(y+3) ≠ 0), ← Finset.prod_union_inter]
  exact Nat.mul_le_mul_left _ (bound.trans (by decide))

/-- The only cases remaining for a finite check at a fixed entry. -/
def Required (s m : ℕ) : Prop :=
  ∀ y : ℕ, 7 ≤ y → y+3 ≤ cap → y ≤ m → m ≤ y+3 →
    (∀ i < 4, s ≤ rad (y+i)) → 19*m ≤ 2 * product y

/-- Turn a rational lower bound for the block radical into a power inequality. -/
theorem passes_of_rational {e a b y : ℕ} (hy : 0 < y) (hpow : b^e*y < a^e)
    (hr : a*y ≤ b*blockRad y) : PassesAt e y := by
  refine ⟨hy, lt_of_mul_lt_mul_left ?_ (Nat.zero_le (b^e))⟩
  calc
    b^e * y^(e+1) = (b^e*y)*y^e := by rw [pow_succ y e, mul_comm (y^e), mul_assoc]
    _ < a^e*y^e := Nat.mul_lt_mul_of_pos_right hpow (by positivity)
    _ = (a*y)^e := (mul_pow _ _ _).symm
    _ ≤ (b*blockRad y)^e := Nat.pow_le_pow_left hr _
    _ = b^e * blockRad y^e := mul_pow _ _ _

theorem passes_of_ratio {y e : ℕ} (he : 100 ≤ e) (hy : 0 < y) (hi : y ≤ cap)
    (hr : 19*y ≤ 12*blockRad y) : PassesAt e y := by
  have bound : 12^100*y < 19^100 :=
    (Nat.mul_le_mul_left _ hi).trans_lt (by decide +kernel)
  exact (passes_of_rational hy bound hr).mono he

theorem ratio_of_screen
    (screen : ∀ m : ℕ, 7 ≤ m → m ≤ cap → 2 ≤ rad m → rad m < 45200 →
      Required (rad m) m)
    {y : ℕ} (hy : 0 < y) (hi : y+3 ≤ cap) : 19*y ≤ 12*blockRad y := by
  by_cases small : y ≤ 6
  · exact (by decide +kernel : ∀ n ≤ 6, 19*n ≤ 12*blockRad n) y small
  obtain ⟨j, hj, least⟩ := Finset.exists_min_image (Finset.range 4)
    (fun i => rad (y+i)) ⟨0, by decide⟩
  have hmin : ∀ i < 4, rad (y+j) ≤ rad (y+i) :=
    fun i h => least i (Finset.mem_range.mpr h)
  rw [Finset.mem_range] at hj
  have claim : 19*(y+j) ≤ 2 * product y := by
    by_cases big : 45200 ≤ rad (y+j)
    · have lo (i : ℕ) (h : i < 4) := big.trans (hmin i h)
      have four : 45200 * 45200 * 45200 * 45200 ≤ product y :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (lo 0 (by decide)) (lo 1 (by decide)))
          (lo 2 (by decide))) (lo 3 (by decide))
      exact (Nat.mul_le_mul_left _ (by omega : y+j ≤ cap)).trans
        (le_trans (by decide) (Nat.mul_le_mul_left 2 four))
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : y+j ≠ 1)
    have h : p ∈ (rad (y+j)).primeFactors := by
      rw [primeFactors_rad]
      exact Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩
    have low := hp.two_le.trans (Nat.le_of_dvd (pos_rad _) (Nat.dvd_of_mem_primeFactors h))
    exact screen (y+j) (by omega) (by omega) low (by omega) y (by omega)
      hi (by omega) (by omega) hmin
  have := product_le hy
  omega

end ErdosWoods.Comparison.Four.Screen
