import Three.BeneluxUpperForm
import Three.BeneluxCentreMinor

/-!
# A necessary lower bound for an entire family of exterior forms

The two endpoint gcds, with the powers of two removed, cannot be
equal in a matching triple. Whichever one is larger contributes its
square to every form on the opposite pair. Strict negativity on one
side and independence on the other eliminate the possibility of zero.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared
open Reduced

/-- Odd part of a common divisor, retaining every odd prime power. -/
def oddGcd (a b : ℕ) := a.gcd b / 2 ^ (a.gcd b).factorization 2

theorem oddGcd_dvd (a b : ℕ) : oddGcd a b ∣ a ∧ oddGcd a b ∣ b :=
  ⟨(Nat.ordCompl_dvd _ 2).trans (Nat.gcd_dvd_left a b),
   (Nat.ordCompl_dvd _ 2).trans (Nat.gcd_dvd_right a b)⟩

theorem oddGcd_coprime {a b : ℕ} (ha : 0 < a) : (oddGcd a b).Coprime 2 :=
  (Nat.coprime_ordCompl Nat.prime_two (Nat.gcd_pos_of_pos_left b ha).ne').symm

theorem radical_dvd {a b : ℕ} (same : a.primeFactors = b.primeFactors) :
    oddRad b ∣ oddGcd a b := by
  have cd : (oddRad b).Coprime 2 := by
    apply Nat.Coprime.symm
    exact disjoint_prod fun p hp =>
      ((Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2).coprime_iff_not_dvd.mpr
        (odd_mem hp).2.2).symm
  apply (cd.pow_right ((a.gcd b).factorization 2)).dvd_of_dvd_mul_left
  unfold oddGcd
  rw [Nat.ordProj_mul_ordCompl_eq_self]
  exact Nat.dvd_gcd (by simpa only [oddRad,same] using odd_dvd a) (odd_dvd b)

theorem oddGcd_ne {x y : ℕ} (hx : 0 < x) (hy : 2 < y)
    (l : x.primeFactors = y.primeFactors)
    (r : (x+2).primeFactors = (y+2).primeFactors) :
    oddGcd x y ≠ oddGcd (x+2) (y+2) := by
  intro h
  have d : oddGcd x y ∣ 2 := by
    have v := (oddGcd_dvd (x+2) (y+2)).1
    rw [←h] at v
    simpa using Nat.dvd_sub v (oddGcd_dvd x y).1
  have one := (oddGcd_coprime hx).eq_one_of_dvd d
  apply endpoints hy
  exact (Nat.dvd_one.mp ((radical_dvd l).trans (dvd_of_eq one))).trans
    (Nat.dvd_one.mp ((radical_dvd r).trans (dvd_of_eq (h.symm.trans one)))).symm

theorem exterior_squares {x y : ℕ} (hx : 0 < x) (n k : ℕ) :
    oddGcd (x+2) (y+2)^2 ∣ (upper_form x y n k).natAbs ∧
    oddGcd x y ^ 2 ∣ (lower_form (x+1) (y+1) n k).natAbs := by
  have ⟨a,b⟩ := oddGcd_dvd x y
  have ⟨c,d⟩ := oddGcd_dvd (x+2) (y+2)
  refine ⟨upper_of_dvd (oddGcd_coprime (by omega)) c d n k,
    lower_of_dvd (oddGcd_coprime hx) ?_ ?_ n k⟩
  · simpa using (Nat.modEq_zero_iff_dvd.mpr a).add_right 1
  · simpa using (Nat.modEq_zero_iff_dvd.mpr b).add_right 1

/-- The same orientation fails for every choice of powers. -/
theorem all_sizes {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) :
    (∀ n k : ℕ, 0 < n+k → oddGcd x y ^ 2 < (upper_form x y n k).natAbs) ∨
    (∀ n k : ℕ, 0 < n+k → oddGcd (x+2) (y+2)^2 <
      (lower_form (x+1) (y+1) n k).natAbs) := by
  have a : x.primeFactors = y.primeFactors := same 0 (by decide)
  have b := same 1 (by decide)
  have c := same 2 (by decide)
  have px : 0 < x := by omega
  rcases (oddGcd_ne px (by omega : 2 < y) a c).lt_or_gt with h|h
  · left
    intro n k pos
    have nz : upper_form x y n k ≠ 0 := by
      intro zero
      have eq := upper_zero_eq hx lt pos zero
      have sq := (dependent_classification (i:=0) px lt a.symm.subset b.symm.subset
        (by decide) (.inl (by omega)) eq).1
      exact centre_ne (m:=2) (n:=1) px lt same (by decide) (by simpa using sq.symm)
    exact (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)).trans_le
      (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) (exterior_squares (y:=y) px n k).1)
  right
  intro n k pos
  have nz := lower_negative (a:=x+1) (b:=y+1) (by omega) (by omega) pos
  exact (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)).trans_le
    (Nat.le_of_dvd (Int.natAbs_pos.mpr nz.ne) (exterior_squares (y:=y) px n k).2)

#print axioms all_sizes

/-- Conditional reduction. The two witnesses for a pair can be
chosen independently. Existence of the witnesses is open. -/
theorem sizes_sufficient
    (test : ∀ a b : ℕ, 1 < a → a < b → 6 ∣ b-a →
      a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
      (∃ n k : ℕ, 0 < n+k ∧ (upper_form a b n k).natAbs ≤ oddGcd a b ^ 2) ∧
      (∃ n k : ℕ, 0 < n+k ∧ (lower_form a b n k).natAbs ≤ oddGcd (a+1) (b+1)^2)) :
    ∀ x y : ℕ, (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) → x = y := by
  apply of_ordered
  intro x y hx lt hy same
  have a : x.primeFactors = y.primeFactors := same 0 (by decide)
  have b := same 1 (by decide)
  have c := same 2 (by decide)
  have h : 1 < x := by
    obtain ⟨p,pr,d⟩ := Nat.exists_prime_and_dvd (show y ≠ 1 by omega)
    have dd := Nat.dvd_of_mem_primeFactors (a.symm.subset
      (Nat.mem_primeFactors.mpr ⟨pr,d,by omega⟩))
    exact pr.one_lt.trans_le (Nat.le_of_dvd hx dd)
  have six := gap_six hx same
  rcases all_sizes h lt same with l|r
  · obtain ⟨n,k,pos,small⟩ := (test x y h lt six a b).1
    exact (l n k pos).not_ge small
  obtain ⟨n,k,pos,small⟩ :=
    (test (x+1) (y+1) (by omega) (by omega) (by simpa using six) b c).2
  exact (r n k pos).not_ge small

#print axioms exterior_squares
#print axioms sizes_sufficient

end ErdosWoods.Three.Benelux.Shared
