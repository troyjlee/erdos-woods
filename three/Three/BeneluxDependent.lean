import Three.Benelux
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.Ring

/-!
# Classifying multiplicatively dependent Benelux pairs

For a matching pair with a common power in either position, lifting
the exponent bounds the larger exponent by two, except for tiny
starts. The square has to occur in the second position. Thus
`y + 1 = (x + 1)^2` and `x + 2` is a power of two. This includes the
small exception `(x,y) = (2,8)`. In particular the gap has no new prime.

The lifting argument is adapted from the three-position independence
proof in `Three.Independent`, with just the two neighbours needed here.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux

namespace Dependent

private theorem mod_four (A : ℕ) : A^2 % 4 = A % 2 := by
  exact_mod_cast Int.sq_emod_four (A : ℤ)

/-- Squaring the base lets the same lifting formula cover the prime two. -/
private theorem lift_square {A p : ℕ} (hA : 1 < A) (hp : p.Prime)
    (hd : p ∣ A^2 - 1) (b : ℕ) :
    emultiplicity p ((A^2)^b - 1) = emultiplicity p ((A^2 - 1)*b) := by
  have ge := Nat.one_le_pow 2 A (by omega)
  have nd : ¬ p ∣ A^2 := fun h => hp.not_dvd_one ((Nat.dvd_sub_iff_right ge h).mp hd)
  rw [emultiplicity_mul hp.prime]
  by_cases pt : p = 2
  · subst p
    have four : 4 ∣ A^2 - 1 := by have := mod_four A; omega
    have h4 := Int.natCast_dvd_natCast.mpr four
    rw [Int.natCast_sub ge] at h4
    have h : (4 : ℤ) ∣ (A : ℤ)^2 - 1 := by exact_mod_cast h4
    have hn : ¬ (2 : ℤ) ∣ (A : ℤ)^2 := by exact_mod_cast nd
    have e := Int.two_pow_sub_pow' b h hn
    rw [← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity,
        ← Int.natCast_emultiplicity, Int.natCast_sub (Nat.one_le_pow _ _ ge),
        Int.natCast_sub ge]
    simpa only [Int.natCast_pow, Nat.cast_ofNat, Int.natCast_one, one_pow] using e
  · simpa only [one_pow] using Nat.emultiplicity_pow_sub_pow hp (hp.odd_of_ne_two pt) hd nd b

private theorem neighbour {v i j : ℕ} (adj : i+1 = j ∨ j+1 = i) :
    v+j ∣ (v+i)^2 - 1 := by
  rw [← one_pow 2, Nat.sq_sub_sq]
  rcases adj with rfl | rfl
  · rw [← Nat.add_assoc]
    exact dvd_mul_right _ _
  · rw [← Nat.add_assoc, Nat.add_sub_cancel]
    exact dvd_mul_left _ _

/-- An upper bound for a neighbour of the larger of two coprime powers. -/
private theorem neighbour_bound {x y i j A a b : ℕ}
    (same : (y+j).primeFactors ⊆ (x+j).primeFactors)
    (adj : i+1 = j ∨ j+1 = i) (cop : a.Coprime b)
    (hx : x+i = A^a) (hy : y+i = A^b) (hA : 1 < A) (hb : 0 < b) (yp : 0 < y) :
    y+j ≤ (A^2 - 1)*b := by
  have dx : x+j ∣ (A^2)^a - 1 := by rw [Nat.pow_right_comm, ← hx]; exact neighbour adj
  have dy : y+j ∣ (A^2)^b - 1 := by rw [Nat.pow_right_comm, ← hy]; exact neighbour adj
  have ha := Nat.one_lt_pow (by decide : 2 ≠ 0) hA
  apply Nat.le_of_dvd (Nat.mul_pos (by omega) hb)
  refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p k hp pk => ?_
  by_cases kz : k = 0
  · simp [kz]
  have pd := (dvd_pow_self p kz).trans pk
  have px : p ∣ x+j := Nat.dvd_of_mem_primeFactors (same
    (Nat.mem_primeFactors.mpr ⟨hp, pd, by omega⟩))
  have hd := Nat.dvd_gcd (px.trans dx) (pd.trans dy)
  rw [Nat.pow_sub_one_gcd_pow_sub_one, cop.gcd_eq_one, pow_one] at hd
  rw [pow_dvd_iff_le_emultiplicity, ← lift_square hA hp hd]
  exact pow_dvd_iff_le_emultiplicity.mp (pk.trans dy)

/-- The neighbour bound rules out all exponents above two once the power exceeds eight. -/
private theorem small_exponent {A b : ℕ} (hA : 1 < A) (high : 8 < A^b)
    (bound : A^b - 1 ≤ (A^2 - 1)*b) : b ≤ 2 := by
  by_contra! big
  have hb : b ≤ A^(b-2) := by
    by_cases eq : b = 3
    · subst b
      have : 3 ≤ A := by
        by_contra! h
        rw [show A = 2 by omega] at high
        contradiction
      simpa using this
    have h : 4 ≤ b := by omega
    refine le_trans ?_ (Nat.pow_le_pow_left hA (b-2))
    clear eq bound high big
    induction b, h using Nat.le_induction with
    | base => decide
    | succ b h ih =>
      rw [show b + 1 - 2 = (b-2)+1 by omega, pow_succ]
      omega
  have h := Nat.mul_le_mul_right (A^2) hb
  rw [← Nat.pow_add, Nat.sub_add_cancel big.le, Nat.mul_comm b] at h
  rw [Nat.sub_mul, Nat.one_mul] at bound
  omega

private theorem square_impossible {x y : ℕ} (hy : 2 < y)
    (same : y.primeFactors ⊆ x.primeFactors)
    (step : ∃ k, y = x*k + 2) (r : y % 4 ≠ 0) : False := by
  obtain ⟨k, eq⟩ := step
  have only (p : ℕ) (hp : p.Prime) (pd : p ∣ y) : p = 2 := by
    have px : p ∣ x := Nat.dvd_of_mem_primeFactors (same
      (Nat.mem_primeFactors.mpr ⟨hp, pd, by omega⟩))
    rw [eq] at pd
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left px k)).mpr pd)
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show y ≠ 1 by omega)
  rw [only p hp hd] at hd
  obtain ⟨q, hq, dq⟩ := Nat.exists_prime_and_dvd (show y/2 ≠ 1 by omega)
  rw [only q hq (dq.trans (Nat.div_dvd_of_dvd hd))] at dq
  omega

private theorem square {x y i m n : ℕ} (ha : 0 < x) (lt : x < y) (hi : i < 2)
    (sub : ∀ j < 2, (y+j).primeFactors ⊆ (x+j).primeFactors)
    (ex : m ≠ 0 ∨ n ≠ 0) (eq : (x+i)^m = (y+i)^n) :
    y+1 = (x+1)^2 := by
  by_cases low : y ≤ 8
  · have small : ∀ a b : Fin 9, 0 < a.val → a.val < b.val →
        (∀ j < 2, (b.val+j).primeFactors ⊆ (a.val+j).primeFactors) →
        b.val+1 = (a.val+1)^2 := by decide +kernel
    exact small ⟨x, by omega⟩ ⟨y, by omega⟩ ha lt sub
  have xl : 1 < x := by
    by_contra! h
    have hx := Nat.primeFactors_eq_empty.mpr (show x = 0 ∨ x = 1 by omega)
    have := Nat.primeFactors_eq_empty.mp (Finset.Subset.antisymm
      ((sub 0 (by decide)).trans hx.subset) (Finset.empty_subset _))
    omega
  have pos : 0 < m.gcd n := by
    rcases ex with z | z
    · exact Nat.gcd_pos_of_pos_left n (by omega)
    · exact Nat.gcd_pos_of_pos_right m (by omega)
  let a := n / m.gcd n
  let b := m / m.gcd n
  have cop : a.Coprime b := (Nat.coprime_div_gcd_div_gcd pos).symm
  obtain ⟨A, hx, hy⟩ := Nat.exists_eq_pow_of_pow_eq_pow (by omega) eq
  change x+i = A^a at hx
  change y+i = A^b at hy
  have ap : 0 < a := by
    by_contra! zero
    rw [Nat.eq_zero_of_le_zero zero, pow_zero] at hx
    omega
  have hA := (Nat.one_lt_pow_iff ap.ne').mp (show 1 < A^a by omega)
  have ab := (Nat.pow_lt_pow_iff_right hA).mp (show A^a < A^b by omega)
  obtain ⟨j, hj, adj⟩ : ∃ j < 2, i+1 = j ∨ j+1 = i := by
    exact ⟨1-i, by omega, by omega⟩
  have bound := neighbour_bound (sub j hj) adj cop hx hy hA (by omega) (by omega)
  have tiny := small_exponent hA (show 8 < A^b by omega) (by omega)
  rw [show b = 2 by omega] at hy
  rw [show a = 1 by omega, pow_one] at hx
  have sq : y+i = (x+i)^2 := by rw [hx, hy]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · simp only [Nat.add_zero] at sq
    have md := mod_four x
    exfalso
    refine square_impossible (by omega) (sub 1 (by decide)) ⟨x-1, ?_⟩ (by omega)
    have H := Nat.sq_sub_sq x 1
    omega
  · exact sq

theorem square_gap {x y : ℕ} (eq : y+1 = (x+1)^2) :
    y = x*(x+2) ∧ y-x = x*(x+1) := by
  have h : y = x*(x+2) := Nat.add_right_cancel (eq.trans (by ring : (x+1)^2 = x*(x+2)+1))
  have aux : y = x*(x+1)+x := h.trans (by ring)
  exact ⟨h, by rw [aux, Nat.add_sub_cancel]⟩

theorem fresh_one {x y : ℕ} (lt : x < y) (eq : y+1 = (x+1)^2) :
    fresh x y = 1 := by
  obtain ⟨hy,hd⟩ := square_gap eq
  have l : x ∣ y := ⟨_,hy⟩
  have r : x+1 ∣ y+1 := eq.symm ▸ dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)
  have h := gap_dvd x y
  rw [Nat.gcd_eq_left l, Nat.gcd_eq_left r, hd] at h
  have hp : 0 < x*(x+1) := by rw [← hd]; omega
  exact Nat.eq_one_of_dvd_one (Nat.dvd_of_mul_dvd_mul_left hp (by simpa using h))

private theorem exact_support {x y : ℕ} (hx : 0 < x)
    (left : y.primeFactors ⊆ x.primeFactors) (eq : y+1 = (x+1)^2) :
    ∃ k : ℕ, x+2 = 2^k := by
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
  intro p hp hd
  have dy : p ∣ y := hd.trans (dvd_trans (dvd_mul_left _ x) (square_gap eq).1.symm.dvd)
  have px := Nat.dvd_of_mem_primeFactors (left
    (Nat.mem_primeFactors.mpr ⟨hp,dy,by rw [(square_gap eq).1]; positivity⟩))
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((Nat.dvd_add_iff_right px).mpr hd)

private theorem bound {x y : ℕ} (h : fresh x y = 1) :
    fresh x y ≤ min (oddRad y) (oddRad (y+1)) := by
  have good (n : ℕ) : 1 ≤ oddRad n :=
    Finset.one_le_prod fun _ hp =>
      (Nat.mem_primeFactors.mp (Finset.mem_erase.mp hp).2).1.one_lt.le
  rw [h]
  exact le_min (good _) (good _)

end Dependent

/-- A common positive power at either position determines the whole pair.
Only one-sided support inclusion is needed. -/
theorem dependent_classification {x y i m n : ℕ} (hx : 0 < x) (lt : x < y)
    (left : y.primeFactors ⊆ x.primeFactors)
    (right : (y+1).primeFactors ⊆ (x+1).primeFactors) (hi : i < 2)
    (ex : m ≠ 0 ∨ n ≠ 0) (eq : (x+i)^m = (y+i)^n) :
    y+1 = (x+1)^2 ∧ (∃ k : ℕ, x+2 = 2^k) ∧ fresh x y = 1 := by
  have sub : ∀ j < 2, (y+j).primeFactors ⊆ (x+j).primeFactors := by
    intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact left
    · exact right
  have h := Dependent.square hx lt hi sub ex eq
  exact ⟨h, Dependent.exact_support hx left h, Dependent.fresh_one lt h⟩

/-- The fresh-prime inequality for every multiplicatively dependent pair. -/
theorem dependent_bound {x y i m n : ℕ} (hx : 0 < x) (lt : x < y)
    (left : x.primeFactors = y.primeFactors)
    (right : (x+1).primeFactors = (y+1).primeFactors) (hi : i < 2)
    (ex : m ≠ 0 ∨ n ≠ 0) (eq : (x+i)^m = (y+i)^n) :
    fresh x y ≤ min (oddRad y) (oddRad (y+1)) :=
  Dependent.bound (dependent_classification hx lt left.symm.subset right.symm.subset hi ex eq).2.2

/-- Conversely all pairs in the classification have matching supports.
Their second entries are multiplicatively dependent. -/
theorem dependent_iff {x y : ℕ} (hx : 0 < x) (lt : x < y) :
    (x.primeFactors = y.primeFactors ∧
      (x+1).primeFactors = (y+1).primeFactors ∧
      ∃ i m n : ℕ, i < 2 ∧ (m ≠ 0 ∨ n ≠ 0) ∧ (x+i)^m = (y+i)^n) ↔
    (y+1 = (x+1)^2 ∧ ∃ k : ℕ, x+2 = 2^k) := by
  constructor
  · rintro ⟨left,right,i,m,n,hi,ex,eq⟩
    obtain ⟨h,hk,_⟩ := dependent_classification hx lt left.symm.subset right.symm.subset hi ex eq
    exact ⟨h,hk⟩
  · rintro ⟨eq,k,hk⟩
    have ne : k ≠ 0 := by rintro rfl; rw [pow_zero] at hk; omega
    have hx2 : 2 ∣ x := (Nat.dvd_add_iff_left (dvd_refl 2)).mpr
      (show 2 ∣ x+2 from hk.symm ▸ dvd_pow_self 2 ne)
    refine ⟨?_, by rw [eq, Nat.primeFactors_pow _ (by decide)], 1, 2, 1,
      by decide, Or.inl (by decide), by rw [pow_one,eq]⟩
    rw [(Dependent.square_gap eq).1, Nat.primeFactors_mul hx.ne' (by omega),
      hk, Nat.primeFactors_prime_pow ne Nat.prime_two]
    exact (Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hx2,hx.ne'⟩))).symm

/-- A match whose given column has at most one prime in its support
necessarily has no fresh prime. -/
theorem single_prime_fresh {x y i : ℕ} (hx : 0 < x) (lt : x < y)
    (left : x.primeFactors = y.primeFactors)
    (right : (x+1).primeFactors = (y+1).primeFactors) (hi : i < 2)
    (small : (x+i).primeFactors.card ≤ 1) : fresh x y = 1 := by
  have same : (x+i).primeFactors = (y+i).primeFactors := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact left
    · exact right
  obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd (show y+i ≠ 1 by omega)
  have mem : p ∈ (x+i).primeFactors :=
    same.symm.subset (Nat.mem_primeFactors.mpr ⟨hp,dp,by omega⟩)
  have uniq (q : ℕ) (h : q ∈ (x+i).primeFactors) : q = p :=
    Finset.card_le_one.mp small q h p mem
  let a := (x+i).primeFactorsList.length
  let b := (y+i).primeFactorsList.length
  have X : x+i = p^a := Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    fun h d => uniq _ (Nat.mem_primeFactors.mpr ⟨h,d,by omega⟩)
  have Y : y+i = p^b := Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    fun h d => uniq _ (same.symm.subset (Nat.mem_primeFactors.mpr ⟨h,d,by omega⟩))
  have ne : b ≠ 0 := by intro h; rw [h,pow_zero] at Y; omega
  have eq : (x+i)^b = (y+i)^a := by
    calc
      (x+i)^b = (p^a)^b := congrArg (·^b) X
      _ = (p^b)^a := Nat.pow_right_comm _ _ _
      _ = (y+i)^a := congrArg (·^a) Y.symm
  exact (dependent_classification hx lt left.symm.subset right.symm.subset hi (.inl ne) eq).2.2

theorem single_prime_bound {x y i : ℕ} (hx : 0 < x) (lt : x < y)
    (left : x.primeFactors = y.primeFactors)
    (right : (x+1).primeFactors = (y+1).primeFactors) (hi : i < 2)
    (small : (x+i).primeFactors.card ≤ 1) :
    fresh x y ≤ min (oddRad y) (oddRad (y+1)) :=
  Dependent.bound (single_prime_fresh hx lt left right hi small)

#print axioms dependent_classification
#print axioms dependent_bound
#print axioms dependent_iff
#print axioms single_prime_bound

end ErdosWoods.Three.Benelux
