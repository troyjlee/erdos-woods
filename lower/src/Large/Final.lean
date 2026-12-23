module

public import Large.Deep
public import Grid.Comparison.ScreenNear
import all Grid.Comparison.ScreenNear
import all Grid.Comparison.ScreenResidues

/-!
# Soundness of the large wheel lower bound

All prime factors of the quotient exceed 2^19. If the quotient has
a repeated prime, there is no room below 2^57 for a third factor, so
the quotient is exactly the square of that prime.
-/

@[expose] public section
namespace ErdosWoods.Comparison.ThreeRange

open Four.Screen

private theorem square_misses_none (n : Nat) : notSquare (n^2) = false := by
  simp only [notSquare, Four.Screen.square_hits, Bool.or_eq_false_iff, Bool.false_or]
  repeat' apply And.intro
  all_goals apply Four.Screen.residue <;> decide +kernel

private theorem residual {q : ℕ} (pos : 0 < q) (hi : q < 2^57)
    (big : ∀ p : ℕ, p.Prime → p ∣ q → 524288 < p) :
    (bif Nat.ble q (524288^2) || notSquare q then q else 524288) ≤ rad q := by
  by_cases sq : Squarefree q
  · have eq : rad q = q := Nat.prod_primeFactors_of_squarefree sq
    simp only [eq, Bool.cond_eq_ite, Bool.or_eq_true, Nat.ble_eq]
    split <;> omega
  rw [Nat.squarefree_iff_prime_squarefree] at sq
  push Not at sq
  obtain ⟨p,hp,hd⟩ := sq
  have pd : p ∣ q := (dvd_mul_right p p).trans hd
  have low := big p hp pd
  obtain ⟨r,eq⟩ := hd
  have one : r = 1 := by
    by_contra ne
    obtain ⟨t,ht,dt⟩ := Nat.exists_prime_and_dvd ne
    have dr : r ∣ q := eq.symm ▸ dvd_mul_left _ _
    have lr := (big t ht (dt.trans dr)).le.trans (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos dr pos) dt)
    have bound := Nat.mul_le_mul (Nat.mul_le_mul low.le low.le) lr
    rw [← eq] at bound
    exact (by decide : ¬524288*524288*524288 < 2^57) (bound.trans_lt hi)
  have eq' : q = p^2 := by rw [eq, one, mul_one, pow_two]
  have high : 524288^2 < q := eq' ▸ Nat.pow_lt_pow_left low (by decide)
  have miss : notSquare q = false := eq' ▸ square_misses_none p
  have off : Nat.ble q (524288^2) = false := by
    rw [← Bool.not_eq_true, Nat.ble_eq]
    exact high.not_ge
  rw [miss, off]
  exact low.le.trans (Nat.le_of_dvd (pos_rad _) (dvd_rad pos hp pd))

theorem deep_le {w n : ℕ} (wheel : Four.Screen.Wheel 524288 w)
    (hn : 0 < n) (hi : n < 2^57) : deep w n ≤ rad n := by
  let d := Nat.gcd n w
  let q := n / Nat.gcd n (d^57)
  have dq : q ∣ n := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have pos : 0 < q := Nat.div_pos (Nat.gcd_le_left _ hn) (Nat.gcd_pos_of_pos_left _ hn)
  have big : ∀ p : ℕ, p.Prime → p ∣ q → 524288 < p := by
    intro p hp hd
    exact lt_of_not_ge fun le => stripped hn hi hp hd
      (Nat.dvd_gcd (hd.trans dq) ((wheel.mem p hp).mpr le))
  have co : Nat.Coprime d (rad q) := by
    apply Nat.coprime_of_dvd
    intro p hp pd pq
    exact stripped hn hi hp (pq.trans (Nat.prod_primeFactors_dvd q)) pd
  have mono (a : ℕ) (ha : a ∣ n) : rad a ∣ rad n :=
    Finset.prod_dvd_prod_of_subset _ _ id (Nat.primeFactors_mono ha hn.ne')
  have eq : rad d = d :=
    Nat.prod_primeFactors_of_squarefree (wheel.sq.squarefree_of_dvd (Nat.gcd_dvd_right _ _))
  have left : d ∣ rad n := eq ▸ mono d (Nat.gcd_dvd_left _ _)
  have dvd := co.mul_dvd_of_dvd_of_dvd left (mono q dq)
  exact (Nat.mul_le_mul_left d (residual pos ((Nat.le_of_dvd hn dq).trans_lt hi) big)).trans
    (Nat.le_of_dvd (pos_rad _) dvd)

theorem largeNear_le {w s n : ℕ} (wheel : Four.Screen.Wheel 524288 w)
    (hn : 0 < n) (hi : n < 2^57) (hs : s ≤ rad n) : largeNear w s n ≤ rad n := by
  simp only [largeNear, Bool.cond_eq_ite]
  split
  · exact deep_le wheel hn hi
  · exact hs

#print axioms deep_le
#print axioms largeNear_le

end ErdosWoods.Comparison.ThreeRange
