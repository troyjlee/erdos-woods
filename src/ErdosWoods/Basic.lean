module

public import Mathlib.Data.Nat.Squarefree

/-!
# Matching blocks and prime support
-/

@[expose] public section

namespace ErdosWoods

/-- Product of distinct prime divisors. We apply it to positive integers. -/
def rad (n : ℕ) := n.primeFactors.prod id

/-- Every prime occurring in the block divides d. -/
def Supported (k n d : ℕ) : Prop :=
  ∀ i < k, ∀ p : ℕ, p.Prime → p ∣ n + i → p ∣ d

/-- No positive integer smaller than the block start is divisible by all its primes. -/
def NoSmallSupport (k : ℕ) : Prop :=
  ∀ n d : ℕ, 0 < d → d < n → ¬ Supported k n d

/-- The desired property at length k. -/
def Separates (k : ℕ) : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y →
    (∀ i < k, (x + i).primeFactors = (y + i).primeFactors) → x = y

theorem support_of_match {k x y : ℕ} (hxy : x < y)
    (h : ∀ i < k, (x + i).primeFactors = (y + i).primeFactors) :
    Supported k y (y - x) := by
  intro i hi p hp hpy
  have hm : p ∈ (y + i).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpy, by omega⟩
  rw [← h i hi] at hm
  simpa only [Nat.add_sub_add_right] using Nat.dvd_sub hpy (Nat.mem_primeFactors.mp hm).2.1

theorem separates_of_noSmallSupport {k : ℕ} (H : NoSmallSupport k) : Separates k := by
  intro x y hx hy h
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact (H y (y - x) (by omega) (by omega) (support_of_match hxy h)).elim
  · exact hxy
  · exact (H x (x - y) (by omega) (by omega)
      (support_of_match hxy fun i hi => (h i hi).symm)).elim

/-- Triple starting at t. Its centre in the manuscript is v = t + 1. -/
def tripleRad (t : ℕ) := rad (t * (t + 1) * (t + 2))

@[simp] theorem primeFactors_rad (x : ℕ) : (rad x).primeFactors = x.primeFactors :=
  Nat.primeFactors_prod_primeFactors x

theorem rad_eq_iff {x y : ℕ} : rad x = rad y ↔ x.primeFactors = y.primeFactors := by
  constructor
  · intro h
    simpa only [primeFactors_rad] using congrArg Nat.primeFactors h
  · intro h
    unfold rad
    rw [h]

theorem separates_iff_rad {k : ℕ} :
    Separates k ↔ ∀ x y : ℕ, 0 < x → 0 < y →
      (∀ i < k, rad (x + i) = rad (y + i)) → x = y := by
  simp only [Separates, rad_eq_iff]

lemma pos_rad (x : ℕ) : 0 < rad x :=
  Finset.prod_pos fun _ hp => (Nat.mem_primeFactors.mp hp).1.pos

end ErdosWoods
