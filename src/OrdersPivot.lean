import OrdersPower
import Mathlib.Data.Finset.Max

/-!
# One local symmetric pivot

For a regular parameter ξ and evaluation map with kernel (ξ), we prove
the exact update of all column ideals. No completeness or analytic
properties are needed once the first rank-two pivot has been cleared.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace ErdosWoods.Comparison.Orders.Symmetric
open Finset
open scoped Classical

variable {R K : Type*} [CommRing R] [Field K]
variable {ξ : R} {M : Pairing R} {n : ℕ}

theorem entry_dvd (h : ξ ∣ M 0 1) (i l : Rows n) :
    ξ ^ (i.val-l.val) ∣ rho n M i l := by
  refine dvd_sum fun j hj => dvd_sum fun k hk => ?_
  split_ifs with he
  · apply Dvd.dvd.mul_right
    apply Dvd.dvd.mul_right
    apply Dvd.dvd.mul_left
    exact (pow_dvd_pow ξ (by omega : i.val-l.val ≤ i.val-j)).trans
      (pow_dvd_pow_of_dvd h _)
  exact dvd_zero _

theorem triangular {A : Pairing K} (h : A 0 1 = 0) (i l : Rows n)
    (hl : l < i) : rho n A i l = 0 := by
  have he : (0:K) ^ (i.val-l.val) ∣ rho n A i l := entry_dvd (zero_dvd_iff.mpr h) _ _
  rw [zero_pow (Nat.sub_ne_zero_of_lt hl),zero_dvd_iff] at he
  exact he

theorem diagonal {A : Pairing K} (h : A 0 1 = 0) (i : Rows n) :
    rho n A i i = A 0 0 ^ i.val * A 1 1 ^ (n-i.val) := by
  unfold rho
  rw [sum_eq_single_of_mem i.val (mem_range.mpr (by omega))]
  · rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · simp [binomial]
    · intro k _ hk
      exact ite_eq_right (by omega)
  · intro j hj hneq
    have hl : i.val-j ≠ 0 := by have := mem_range.mp hj; omega
    exact sum_eq_zero fun k _ => by simp [binomial,h,zero_pow hl]

/-- A triangular layer forces exactly the active coordinates to vanish. -/
theorem clear {A : Pairing K} (h : A 0 1 = 0) (hX : A 0 0 ≠ 0) (hY : A 1 1 ≠ 0)
    (c : Rows n → K) (b : ℕ) :
    (∀ i : Rows n, b < i.val → ∑ l, rho n A i l * c l = 0) ↔
    (∀ l : Rows n, b < l.val → c l = 0) := by
  constructor
  · intro hz l hl
    by_contra hn
    let s := univ.filter fun i : Rows n => b < i.val ∧ c i ≠ 0
    have hs : s.Nonempty := ⟨l,mem_filter.mpr ⟨mem_univ _,hl,hn⟩⟩
    let i := s.max' hs
    obtain ⟨hi, hc⟩ := (mem_filter.mp (s.max'_mem hs)).2
    have e := hz i hi
    rw [sum_eq_single_of_mem i (mem_univ i), diagonal h] at e
    · exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hX) (pow_ne_zero _ hY)) hc e
    intro j _ hj
    rcases lt_or_gt_of_ne hj with hlt|hgt
    · rw [triangular h _ _ hlt,zero_mul]
    have h0 : c j = 0 := by
      by_contra hne
      have hj' : j ∈ s := mem_filter.mpr ⟨mem_univ _,lt_trans hi hgt,hne⟩
      exact (not_le_of_gt hgt) (s.le_max' j hj')
    rw [h0,mul_zero]
  · intro he i hi
    refine sum_eq_zero fun l _ => ?_
    by_cases hl : l < i
    · rw [triangular h _ _ hl,zero_mul]
    rw [he l (hi.trans_le (le_of_not_gt hl)),mul_zero]

/-- The lower columns still vanish when only ξ^l has been imposed.
This makes the block test insensitive to the truncation at b. -/
theorem lower_vanish (h : ξ ∣ M 0 1) (i : Rows n) (b : ℕ) (hb : b < i.val)
    (c : Rows n → R) :
    ξ^(b+1) ∣ (∑ l, rho n M i l * (ξ^(min b l.val)*c l)) -
      ξ^b * (∑ l, rho n M i l * c l) := by
  rw [mul_sum, ← sum_sub_distrib]
  refine dvd_sum fun l _ => ?_
  by_cases hl : b ≤ l.val
  · rw [min_eq_left hl,mul_left_comm,sub_self]
    exact dvd_zero _
  rw [min_eq_right (le_of_not_ge hl)]
  have d := entry_dvd h i l
  apply dvd_sub
  · rw [← mul_assoc]
    apply Dvd.dvd.mul_right
    have ht := mul_dvd_mul d (dvd_refl (ξ^l.val))
    rw [← pow_add] at ht
    exact (pow_dvd_pow ξ (by omega : b+1 ≤ i.val-l.val+l.val)).trans ht
  rw [pow_succ]
  apply mul_dvd_mul (dvd_refl _)
  exact ((dvd_pow (dvd_refl ξ) (by omega : i.val-l.val ≠ 0)).trans d).mul_right _

theorem step (θ : R →+* K) (ker : ∀ a, θ a = 0 ↔ ξ ∣ a)
    (reg : IsRegular ξ) (h : ξ ∣ M 0 1)
    (hX : θ (M 0 0) ≠ 0) (hY : θ (M 1 1) ≠ 0) (b : ℕ) (c : Rows n → R) :
    (∀ i : Rows n, b < i.val →
      ξ^(b+1) ∣ ∑ l, rho n M i l * (ξ^(min b l.val)*c l)) ↔
    (∀ l : Rows n, b < l.val → ξ ∣ c l) := by
  have h0 : (M.map θ) 0 1 = 0 := (ker _).mpr h
  have ok := clear h0 hX hY (fun i => θ (c i)) b
  simp only [ker] at ok
  rw [← ok]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  have hv := lower_vanish h i b hi c
  have ht : ∀ x y : R, ξ^(b+1) ∣ x-y → ((ξ^(b+1) ∣ x) ↔ ξ^(b+1) ∣ y) := by
    intro x y d
    constructor
    · exact fun dx => by simpa using dvd_sub dx d
    · exact fun dy => by simpa using dvd_add d dy
  rw [ht _ _ hv,pow_succ,(reg.pow b).1.dvd_cancel_left, ← ker,map_sum, ← rho_map]
  simp only [Matrix.map_apply,map_mul]

#print axioms step
end ErdosWoods.Comparison.Orders.Symmetric
