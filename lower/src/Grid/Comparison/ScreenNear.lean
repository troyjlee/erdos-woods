module

public import Grid.Comparison.ScreenRows
public import Grid.Comparison.ScreenResidues
public import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# Certified lower bounds for the neighbouring radicals

Take out the full powers of every prime up to 3600 with two gcds.
A composite remaining factor either has two distinct prime divisors or
is a prime power of exponent two, three or four. A fourth power is a
square, and a fifth power of a prime above 3600 already exceeds the range.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Screen

theorem dvd_rad {p n : ℕ} (hn : 0 < n) (hp : p.Prime) (hd : p ∣ n) :
    p ∣ rad n := by
  apply Nat.dvd_of_mem_primeFactors
  rw [primeFactors_rad]
  exact Nat.mem_primeFactors.mpr ⟨hp, hd, hn.ne'⟩

private theorem lower_bounds (q : ℕ) : lower q ≤ q ∧ lower q ≤ 12960000 := by
  unfold lower
  simp only [Bool.cond_eq_ite, Nat.ble_eq]
  split_ifs <;> omega

theorem lower_le {q : ℕ} (pos : 0 < q) (hi : q < 2^59)
    (big : ∀ p : ℕ, p.Prime → p ∣ q → 3600 ≤ p) :
    lower q ≤ rad q := by
  by_cases one : q = 1
  · exact (lower_bounds q).1.trans (one.symm ▸ pos_rad q)
  by_cases pp : IsPrimePow q
  · obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff q).mp pp
    have hd : p ∣ p^k := dvd_pow_self p hk.ne'
    have low := big _ hp hd
    have bound : k < 5 := by
      by_contra high
      have ll := (Nat.pow_le_pow_left low 5).trans
        (Nat.pow_le_pow_right hp.pos (by omega : 5 ≤ k))
      exact (by decide : ¬3600^5 < 2^59) (ll.trans_lt hi)
    refine le_trans ?_ (Nat.le_of_dvd (pos_rad _) (dvd_rad pos hp hd))
    have sq : 12960000 ≤ p^2 := Nat.pow_le_pow_left low 2
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl|rfl|rfl|rfl
    · rw [pow_one]
      exact (lower_bounds _).1
    · rwa [lower_square sq]
    · rw [lower_cube (sq.trans (Nat.pow_le_pow_right hp.pos (by decide : 2 ≤ 3)))]
      exact low
    · have sq' : 12960000 ≤ (p^2)^2 := sq.trans
        (Nat.le_self_pow (by decide) _)
      rw [show p^4 = (p^2)^2 by rw [← pow_mul], lower_square sq']
      exact low
  obtain ⟨p, hp, r, hr, ne⟩ :=
    (Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega : 2 ≤ q)).mp pp
  obtain ⟨pp, dp, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨pr, dr, _⟩ := Nat.mem_primeFactors.mp hr
  have hd := ((Nat.coprime_primes pp pr).mpr ne).mul_dvd_of_dvd_of_dvd
    (dvd_rad pos pp dp) (dvd_rad pos pr dr)
  exact (lower_bounds _).2.trans ((Nat.mul_le_mul (big _ pp dp) (big _ pr dr)).trans
    (Nat.le_of_dvd (pos_rad _) hd))

/-- No prime of `d` survives division by this gcd. -/
private theorem stripped {n d p r : ℕ} (hn : 0 < n) (hi : n < 2^r) (hp : p.Prime)
    (hd : p ∣ n / Nat.gcd n (d^r)) : ¬p ∣ d := by
  intro h
  have ord := Nat.ordProj_dvd n p
  have small : n.factorization p ≤ r := by
    by_contra large
    have := ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : r ≤ n.factorization p)).trans (Nat.pow_le_pow_left hp.two_le _)).trans
      (Nat.le_of_dvd hn ord)
    exact (Nat.not_lt_of_ge this) hi
  have dv := Nat.dvd_gcd ord ((Nat.pow_dvd_pow p small).trans (pow_dvd_pow_of_dvd h r))
  have bad := Nat.mul_dvd_mul dv hd
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), ← pow_succ] at bad
  exact Nat.pow_succ_factorization_not_dvd hn.ne' hp bad

/-- After taking out the small primes, the two factors have disjoint
prime support and all prime factors of the residual quotient are large. -/
theorem strip_spec {n r : ℕ} (hn : 0 < n) (hi : n < 2^r) :
    let d := Nat.gcd n wheel
    let q := n / Nat.gcd n (d^r)
    0 < q ∧ q < 2^r ∧ (∀ p : ℕ, p.Prime → p ∣ q → 3600 ≤ p) ∧ d * rad q ≤ rad n := by
  let d := Nat.gcd n wheel
  let q := n / Nat.gcd n (d^r)
  have dd : d ∣ n := Nat.gcd_dvd_left _ _
  have dq : q ∣ n := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have pos : 0 < q := Nat.div_pos (Nat.gcd_le_left _ hn) (Nat.gcd_pos_of_pos_left _ hn)
  have big : ∀ p : ℕ, p.Prime → p ∣ q → 3600 ≤ p := by
    intro p hp hd
    by_contra small
    exact stripped hn hi hp hd (Nat.dvd_gcd (hd.trans dq)
      ((full_wheel.mem _ hp).mpr (by omega)))
  have co : Nat.Coprime d (rad q) := by
    refine Nat.coprime_of_dvd ?_
    intro p hp pd pq
    have mem := Nat.mem_primeFactors.mpr ⟨hp, pq, (pos_rad q).ne'⟩
    rw [primeFactors_rad] at mem
    exact stripped hn hi hp (Nat.dvd_of_mem_primeFactors mem) pd
  have mono (a : ℕ) (ha : a ∣ n) : rad a ∣ rad n :=
    Finset.prod_dvd_prod_of_subset _ _ id (Nat.primeFactors_mono ha hn.ne')
  have eq : rad d = d :=
    Nat.prod_primeFactors_of_squarefree (full_wheel.sq.squarefree_of_dvd
      (Nat.gcd_dvd_right _ _))
  have dvd := co.mul_dvd_of_dvd_of_dvd (eq ▸ mono d dd) (mono q dq)
  exact ⟨pos, (Nat.le_of_dvd hn dq).trans_lt hi, big, Nat.le_of_dvd (pos_rad _) dvd⟩

theorem near_le {s n : ℕ} (hn : 0 < n) (hi : n < 2^59) (hs : s ≤ rad n) :
    near s n ≤ rad n := by
  let d := Nat.gcd n wheel
  let q := n / Nat.gcd n (d^59)
  obtain ⟨pos, high, big, dvd⟩ := strip_spec hn hi
  have b := (Nat.mul_le_mul_left d (lower_le pos high big)).trans dvd
  simp only [near, Bool.cond_eq_ite]
  split
  · exact b
  · exact hs

end ErdosWoods.Comparison.Four.Screen
