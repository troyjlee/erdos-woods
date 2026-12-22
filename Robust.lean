import FourBound

/-!
# Allowing specified primes to be ignored in a four-term comparison

If all the mismatches from the larger block occur in a finite set of
primes, their product must be large. We also apply this to each of the
two neighbours of a hypothetical three-term match.
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024
namespace ErdosWoods
open Comparison Comparison.Four Finset

/-- If a divisor covers three terms and part of the fourth, charge the
remaining primes individually. The same lemma works at either end. -/
theorem missed_product {k y d M : ℕ} (h : PassesAt k y) (hd : 0 < d) (le : d ≤ y)
    (hm : 0 < M) (cover : Supported 4 y (d*M)) :
    y < M^k := by
  have dvd : blockRad y ∣ d*M := by
    simpa [prod_range_succ, blockRad] using (supported_iff_rad_dvd h.1).mp cover
  have up := (Nat.le_of_dvd (Nat.mul_pos hd hm) dvd).trans (Nat.mul_le_mul_right M le)
  have lt := h.2.trans_le (Nat.pow_le_pow_left up k)
  rw [Nat.pow_succ, Nat.mul_pow] at lt
  exact Nat.lt_of_mul_lt_mul_left lt

/-- The exceptional primes may depend on the two starts. -/
theorem distinguish_outside {k x y : ℕ} (h : PassesAt k y) (lt : x < y)
    {S : Finset ℕ} (nz : 0 ∉ S) (small : S.prod id ^ k ≤ y) :
    ∃ i < 4, ∃ p : ℕ, p.Prime ∧ p ∉ S ∧ p ∣ y+i ∧ ¬p ∣ x+i := by
  by_contra! nope
  have pos : 0 < S.prod id := by
    apply prod_pos
    intro p hp
    exact Nat.pos_of_ne_zero fun e => nz (e ▸ hp)
  apply small.not_gt
  refine missed_product h (Nat.sub_pos_of_lt lt) (Nat.sub_le y x) pos ?_
  intro i hi p hp hpy
  by_cases mem : p ∈ S
  · exact dvd_mul_of_dvd_right (dvd_prod_of_mem id mem) _
  apply dvd_mul_of_dvd_left
  simpa only [Nat.add_sub_add_right] using Nat.dvd_sub hpy (nope i hi p hp mem hpy)

theorem four_ignoring {x y : ℕ} {S : Finset ℕ}
    (nz : 0 ∉ S) (small : S.prod id ^ 1000 ≤ max x y)
    (agree : ∀ i < 4, ∀ p : ℕ, p.Prime → p ∉ S → (p ∣ x+i ↔ p ∣ y+i)) :
    x = y := by
  rcases lt_trichotomy x y with lt | eq | gt
  · rw [max_eq_right lt.le] at small
    have hy : 0 < y := by omega
    obtain ⟨i, hi, p, hp, hs, hd, hn⟩ :=
      distinguish_outside (k := 1000) ⟨hy,four_radical hy⟩ lt nz small
    exact (hn ((agree i hi p hp hs).mpr hd)).elim
  · exact eq
  rw [max_eq_left gt.le] at small
  have hx : 0 < x := by omega
  obtain ⟨i, hi, p, hp, hs, hd, hn⟩ :=
    distinguish_outside (k := 1000) ⟨hx,four_radical hx⟩ gt nz small
  exact (hn ((agree i hi p hp hs).mp hd)).elim

/-- Product of the primes of an integer that are absent from the gap. -/
noncomputable def outside (n d : ℕ) : ℕ := (n.primeFactors.filter (fun p => ¬p ∣ d)).prod id

lemma outside_pos (n d : ℕ) : 0 < outside n d :=
  prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos

lemma outside_cover {n d p : ℕ} (hn : 0 < n) (hp : p.Prime) (hd : p ∣ n) :
    p ∣ d * outside n d := by
  by_cases h : p ∣ d
  · exact dvd_mul_of_dvd_left h _
  apply dvd_mul_of_dvd_right
  exact dvd_prod_of_mem id (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩, h⟩)

/-- In a matching triple, both outer neighbours of the larger triple
must contain substantial products of primes that do not divide the gap. -/
theorem triple_neighbours {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (match3 : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) :
    y-1 < outside (y-1) (y-x)^1000 ∧ y < outside (y+3) (y-x)^1000 := by
  have h := support_of_match lt match3
  have hd : 0 < y-x := by omega
  have hy : 0 < y := by omega
  have hl : 0 < y-1 := by omega
  constructor
  · refine missed_product (k := 1000) ⟨hl, four_radical hl⟩ hd (by omega)
      (outside_pos _ _) ?_
    intro i hi p hp dvd
    rcases i with _ | i
    · exact outside_cover hl hp dvd
    rw [show y-1+(i+1) = y+i by omega] at dvd
    exact dvd_mul_of_dvd_left (h i (by omega) p hp dvd) _
  · refine missed_product (k := 1000) ⟨hy, four_radical hy⟩ hd (by omega)
      (outside_pos _ _) ?_
    intro i hi p hp dvd
    by_cases small : i < 3
    · exact dvd_mul_of_dvd_left (h i small p hp dvd) _
    have e : i = 3 := by omega
    subst i
    exact outside_cover (by omega) hp dvd

theorem prime_outside {n d p : ℕ} (hp : p.Prime) (h : p ∣ outside n d) :
    p ∣ n ∧ ¬p ∣ d := by
  obtain ⟨q,mem,hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
  obtain ⟨mq,hq⟩ := mem_filter.mp mem
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp mq
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp pr).mp hpq
  exact ⟨dv,hq⟩

/-- The two products require disjoint sets of primes. -/
theorem triple_neighbours_coprime {x y : ℕ} (lt : x < y)
    (match3 : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) :
    Nat.Coprime (outside (y-1) (y-x)) (outside (y+3) (y-x)) := by
  apply Nat.coprime_of_dvd
  intro p hp left right
  obtain ⟨dl, absent⟩ := prime_outside hp left
  have dr := (prime_outside hp right).1
  have dv : p ∣ 2^2 := by
    rw [show 2^2 = y+3-(y-1) by omega]
    exact Nat.dvd_sub dr dl
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow dv)
  apply absent
  have h := support_of_match lt match3
  by_cases two : 2 ∣ y
  · exact h 0 (by decide) 2 Nat.prime_two two
  exact h 1 (by decide) 2 Nat.prime_two (by omega)

#print axioms triple_neighbours_coprime
#print axioms distinguish_outside
#print axioms four_ignoring
#print axioms triple_neighbours
end ErdosWoods
