import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Two overlapping Benelux pairs

A three-term match forces one of the two overlaps to have a
product of new gap primes larger than the odd radical of its outer
endpoint. The proposed two-term upper bound
in `sufficient` is an open hypothesis.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux

def oddRad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors.erase 2, p

/-- Primes of the gap outside the two positions of the larger start. -/
def fresh (a b : ℕ) : ℕ :=
  ∏ p ∈ (b-a).primeFactors.filter (fun p => ¬p ∣ b ∧ ¬p ∣ b+1), p

theorem disjoint_prod {s : Finset ℕ} {m : ℕ}
    (h : ∀ p ∈ s, Nat.Coprime m p) : Nat.Coprime m (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    exact (h p (Finset.mem_insert_self _ _)).mul_right
      (ih fun q hq => h q (Finset.mem_insert_of_mem hq))

/-- Each prime counted by fresh survives division by both common factors. -/
theorem gap_dvd (a b : ℕ) :
    Nat.gcd a b * Nat.gcd (a+1) (b+1) * fresh a b ∣ b-a := by
  have d₀ := Nat.dvd_sub (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left a b)
  have d₁ : Nat.gcd (a+1) (b+1) ∣ b-a := by
    simpa using Nat.dvd_sub (Nat.gcd_dvd_right (a+1) (b+1)) (Nat.gcd_dvd_left (a+1) (b+1))
  have co := Nat.Coprime.of_dvd (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_right (a+1) (b+1))
    (show Nat.Coprime b (b+1) by simp)
  have extra : fresh a b ∣ b-a :=
    (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd _)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (co.mul_dvd_of_dvd_of_dvd d₀ d₁) extra
  apply disjoint_prod
  intro p hp
  obtain ⟨mem, h₀, h₁⟩ := Finset.mem_filter.mp hp
  have pr := (Nat.mem_primeFactors.mp mem).1
  apply Nat.Coprime.of_dvd (mul_dvd_mul (Nat.gcd_dvd_right a b)
    (Nat.gcd_dvd_right (a+1) (b+1))) (dvd_refl p)
  exact ((pr.coprime_iff_not_dvd.mpr h₀).mul_right (pr.coprime_iff_not_dvd.mpr h₁)).symm

/-- The determinant of the two reduced columns equals the gap divided
by the two common factors. -/
theorem determinant {a b : ℕ} (lt : a < b) :
    let u := Nat.gcd a b
    let v := Nat.gcd (a+1) (b+1)
    (b/u) * ((a+1)/v) = (a/u) * ((b+1)/v) + (b-a)/(u*v) := by
  intro u v
  have ua : u ∣ a := Nat.gcd_dvd_left _ _
  have ub : u ∣ b := Nat.gcd_dvd_right _ _
  have va : v ∣ a+1 := Nat.gcd_dvd_left _ _
  have vb : v ∣ b+1 := Nat.gcd_dvd_right _ _
  have divides : u*v ∣ b-a := dvd_trans (dvd_mul_right _ (fresh a b)) (gap_dvd a b)
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos divides (Nat.sub_pos_of_lt lt))
  rw [Nat.mul_add, Nat.mul_div_cancel' divides,
    mul_mul_mul_comm u v (b/u), mul_mul_mul_comm u v (a/u),
    Nat.mul_div_cancel' ua, Nat.mul_div_cancel' ub, Nat.mul_div_cancel' va, Nat.mul_div_cancel' vb]
  rw [Nat.mul_add b, Nat.mul_add a, Nat.mul_one, Nat.mul_one, Nat.mul_comm b a]
  omega

theorem odd_mem {n p : ℕ} (hp : p ∈ n.primeFactors.erase 2) :
    p ∣ n ∧ ¬p ∣ 1 ∧ ¬p ∣ 2 := by
  obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hp
  obtain ⟨pr, dv, _⟩ := Nat.mem_primeFactors.mp mem
  exact ⟨dv, pr.not_dvd_one, fun h =>
    (Nat.prime_two.eq_one_or_self_of_dvd p h).elim pr.ne_one ne⟩

private theorem has_odd_prime {n : ℕ} (hn : 2 < n) (h4 : ¬4 ∣ n) :
    ∃ p, p ∈ n.primeFactors.erase 2 := by
  by_cases even : 2 ∣ n
  · obtain ⟨m, rfl⟩ := even
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    refine ⟨p, Finset.mem_erase.mpr ⟨?_, Nat.mem_primeFactors.mpr
      ⟨hp, dvd_mul_of_dvd_right hd 2, by omega⟩⟩⟩
    rintro rfl
    omega
  · obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    exact ⟨p, Finset.mem_erase.mpr ⟨fun e => even (e ▸ hd),
      Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩⟩⟩

theorem odd_dvd (n : ℕ) : oddRad n ∣ n :=
  (Finset.prod_dvd_prod_of_subset _ _ id (Finset.erase_subset 2 n.primeFactors)).trans
    (Nat.prod_primeFactors_dvd n)

theorem endpoints {y : ℕ} (hy : 2 < y) : oddRad y ≠ oddRad (y+2) := by
  intro eq
  by_cases h : 4 ∣ y
  · obtain ⟨p, hp⟩ := has_odd_prime (show 2 < y+2 by omega) (by omega)
    have dv : p ∣ oddRad (y+2) := Finset.dvd_prod_of_mem id hp
    rw [← eq] at dv
    exact (odd_mem hp).2.2 (by simpa using Nat.dvd_sub (odd_mem hp).1 (dv.trans (odd_dvd y)))
  · obtain ⟨p, hp⟩ := has_odd_prime hy h
    have dv : p ∣ oddRad y := Finset.dvd_prod_of_mem id hp
    rw [eq] at dv
    exact (odd_mem hp).2.2 (by simpa using Nat.dvd_sub (dv.trans (odd_dvd _)) (odd_mem hp).1)

private theorem compare {n a b : ℕ} (lt : a < b)
    (hit : ∀ p ∈ n.primeFactors.erase 2, p ∣ b-a ∧ ¬p ∣ b ∧ ¬p ∣ b+1) :
    oddRad n ≤ fresh a b := by
  apply Finset.prod_le_prod_of_subset_of_one_le
  · intro p hp
    obtain ⟨hd,rest⟩ := hit p hp
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨(Nat.mem_primeFactors.mp (Finset.mem_erase.mp hp).2).1,hd,by omega⟩,rest⟩
  · intro p hp _
    exact (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.one_lt.le

/-- Just the two endpoint inclusions force a strict inequality on one overlap. -/
theorem obstruction {x y : ℕ} (lt : x < y) (hy : 2 < y)
    (left : y.primeFactors ⊆ x.primeFactors)
    (right : (y+2).primeFactors ⊆ (x+2).primeFactors) :
    oddRad y < fresh x y ∨ oddRad (y+2) < fresh (x+1) (y+1) := by
  have L : oddRad (y+2) ≤ fresh x y := by
    apply compare lt
    intro p hp
    obtain ⟨dv, h1, h2⟩ := odd_mem hp
    have dx := Nat.dvd_of_mem_primeFactors (right (Finset.mem_erase.mp hp).2)
    exact ⟨by simpa using Nat.dvd_sub dv dx, fun h => h2 (by simpa using Nat.dvd_sub dv h),
      fun h => h1 (by simpa using Nat.dvd_sub dv h)⟩
  have R : oddRad y ≤ fresh (x+1) (y+1) := by
    apply compare (by omega)
    intro p hp
    obtain ⟨dv, h1, h2⟩ := odd_mem hp
    have dx := Nat.dvd_of_mem_primeFactors (left (Finset.mem_erase.mp hp).2)
    exact ⟨by simpa using Nat.dvd_sub dv dx, fun h => h1 (by simpa using Nat.dvd_sub h dv),
      fun h => h2 (by simpa [Nat.add_assoc] using Nat.dvd_sub h dv)⟩
  rcases (endpoints hy).lt_or_gt with h | h
  · exact Or.inl (h.trans_le L)
  · exact Or.inr (h.trans_le R)

/-- It suffices to exclude ordered positive matches with larger start above two. -/
theorem of_ordered
    (test : ∀ x y : ℕ, 0 < x → x < y → 2 < y →
      (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) → False) :
    ∀ x y : ℕ, (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) → x = y := by
  have exclude {x y : ℕ} (lt : x < y)
      (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) : False := by
    have a : x.primeFactors = y.primeFactors := same 0 (by decide)
    have b := same 1 (by decide)
    have c := same 2 (by decide)
    have pos : 0 < x := by
      by_contra! h
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show y+1 ≠ 1 by omega)
      have hit := Nat.dvd_of_mem_primeFactors (b.symm.subset
        (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩))
      exact hp.not_dvd_one (by simpa [show x = 0 by omega] using hit)
    have hy : 2 < y := by
      by_contra! h
      have hit := Nat.dvd_of_mem_primeFactors (a.symm.subset
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by omega, by omega⟩))
      omega
    exact test x y pos lt hy same
  intro x y same
  rcases lt_trichotomy x y with lt | eq | gt
  · exact (exclude lt same).elim
  · exact eq
  · exact (exclude gt fun i hi => (same i hi).symm).elim

/-- A sufficient condition for length three. The bound on all two-term
matches remains to be proved. -/
theorem sufficient
    (bound : ∀ a b : ℕ, 0 < a → a < b → a.primeFactors = b.primeFactors →
      (a+1).primeFactors = (b+1).primeFactors →
      fresh a b ≤ min (oddRad b) (oddRad (b+1))) :
    ∀ x y : ℕ, (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) → x = y := by
  apply of_ordered
  intro x y pos lt hy same
  have a : x.primeFactors = y.primeFactors := same 0 (by decide)
  have b : (x+1).primeFactors = (y+1).primeFactors := same 1 (by decide)
  have c : (x+2).primeFactors = (y+2).primeFactors := same 2 (by decide)
  rcases obstruction lt hy a.symm.subset c.symm.subset with L | R
  · exact L.not_ge (le_trans (bound x y pos lt a b) (min_le_left _ _))
  · exact R.not_ge (le_trans (bound (x+1) (y+1) (by omega) (by omega) b c) (min_le_right _ _))

#print axioms gap_dvd
#print axioms determinant
#print axioms obstruction
#print axioms sufficient
end ErdosWoods.Three.Benelux
