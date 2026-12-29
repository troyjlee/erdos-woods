import Three.BeneluxTripleSum
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp

/-!
# Three distinct primes witnessing the strict inequality

For each position choose a prime minimizing the ratio of its old
multiplicity to its new one. The product of the three denominators
is a common exponent for the weighted inequality.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ErdosWoods.Three.Benelux

theorem ratio_pos {b p : ℕ} (h : p ∈ b.primeFactors) :
    0 < b.factorization p := by
  rw [←Nat.support_factorization, Finsupp.mem_support_iff] at h
  exact Nat.pos_of_ne_zero h

/-- Pick a prime at which the multiplicity ratio is minimal. Either entry
may be the larger of the two. -/
theorem ratio_prime {a b : ℕ} (ha : 0 < a) (gt : 1 < b) :
    ∃ p ∈ b.primeFactors, b^(a.factorization p) ∣ a^(b.factorization p) := by
  have hb : 0 < b := by omega
  have non : b.primeFactors.Nonempty := by
    obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
    exact ⟨p,Nat.mem_primeFactors.mpr ⟨hp,dp,hb.ne'⟩⟩
  obtain ⟨p,hp,minimal⟩ := Finset.exists_min_image b.primeFactors
    (fun p => (a.factorization p : ℚ) / b.factorization p) non
  refine ⟨p,hp,?_⟩
  rw [←Nat.factorization_le_iff_dvd (Nat.pow_pos hb).ne' (Nat.pow_pos ha).ne',
    Nat.factorization_pow,Nat.factorization_pow]
  intro q
  rw [Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul]
  by_cases hq : q ∈ b.primeFactors
  · have lo := (div_le_div_iff₀ (by exact_mod_cast ratio_pos hp)
      (by exact_mod_cast ratio_pos hq)).mp (minimal q hq)
    rw [mul_comm (b.factorization p)]
    exact_mod_cast lo
  · rw [←Nat.support_factorization, Finsupp.mem_support_iff, not_ne_iff] at hq
    rw [hq,mul_zero]
    exact Nat.zero_le _

private theorem pick {a b : ℕ} (ha : 0 < a) (lt : a < b) :
    ∃ p ∈ b.primeFactors, b^(a.factorization p) ∣ a^(b.factorization p) :=
  ratio_prime ha (by omega)

private theorem separate {a b p : ℕ} (hp : p ∈ b.primeFactors)
    (lt : a < b) (ha : 0 < a) (cap : b^(a.factorization p) ∣ a^(b.factorization p)) :
    a.factorization p < b.factorization p := by
  by_contra! h
  have := (Nat.pow_le_pow_right (ha.trans lt) h).trans (Nat.le_of_dvd (Nat.pow_pos ha) cap)
  exact (Nat.pow_lt_pow_left lt (ratio_pos hp).ne').not_ge this

private theorem combine {a b c d e f : ℕ} (B : 0 < b) (D : 0 < d) (F : 0 < f)
    (h : a*(d*f)+c*(b*f)+e*(b*d) < b*d*f) :
    (a:ℚ)/b + (c:ℚ)/d + (e:ℚ)/f < 1 := by
  have : (a:ℚ)*(d*f)+c*(b*f)+e*(b*d) < (b:ℚ)*d*f := by exact_mod_cast h
  field_simp
  nlinarith only [this]

theorem three_primes {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (left : x.primeFactors = y.primeFactors)
    (mid : (x+1).primeFactors = (y+1).primeFactors)
    (right : (x+2).primeFactors = (y+2).primeFactors) :
    ∃ p ∈ y.primeFactors, ∃ q ∈ (y+1).primeFactors, ∃ r ∈ (y+2).primeFactors,
      p ≠ q ∧ q ≠ r ∧ p ≠ r ∧
      (x.factorization p : ℚ)/y.factorization p +
      ((x+1).factorization q : ℚ)/(y+1).factorization q +
      ((x+2).factorization r : ℚ)/(y+2).factorization r < 1 := by
  obtain ⟨p,hp,a⟩ := pick hx lt
  obtain ⟨q,hq,b⟩ := pick (Nat.succ_pos x) (show x+1 < y+1 by omega)
  obtain ⟨r,hr,c⟩ := pick (by omega) (show x+2 < y+2 by omega)
  refine ⟨p,hp,q,hq,r,hr,?_,?_,?_,?_⟩
  · rintro rfl
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one
      ((Nat.dvd_add_iff_right (Nat.dvd_of_mem_primeFactors hp)).mpr (Nat.dvd_of_mem_primeFactors hq))
  · rintro rfl
    exact (Nat.prime_of_mem_primeFactors hq).not_dvd_one
      ((Nat.dvd_add_iff_right (Nat.dvd_of_mem_primeFactors hq)).mpr (Nat.dvd_of_mem_primeFactors hr))
  · rintro rfl
    have P := Nat.prime_of_mem_primeFactors hp
    have ap := separate hp lt hx a
    have ar := separate hr (by omega) (by omega) c
    have l := ratio_pos (left.symm.subset hp)
    have t := ratio_pos (right.symm.subset hr)
    have u : p^2 ∣ y := (P.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
    have v : p^2 ∣ y+2 := (P.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
    have hi := Nat.le_of_dvd (by decide : 0 < 2) ((Nat.dvd_add_iff_right u).mpr v)
    exact (by decide : ¬ 2^2 ≤ (2:ℕ)) ((Nat.pow_le_pow_left P.two_le 2).trans hi)
  · have u := pow_dvd_pow_of_dvd a ((y+1).factorization q * (y+2).factorization r)
    have v := pow_dvd_pow_of_dvd b (y.factorization p * (y+2).factorization r)
    have w := pow_dvd_pow_of_dvd c (y.factorization p * (y+1).factorization q)
    rw [←pow_mul,←pow_mul,←mul_assoc (y.factorization p)] at u
    rw [←pow_mul,←pow_mul,←mul_assoc ((y+1).factorization q),
      mul_comm ((y+1).factorization q) (y.factorization p)] at v
    rw [←pow_mul,←pow_mul,mul_comm ((y+2).factorization r)] at w
    have pos := Nat.mul_pos (Nat.mul_pos (ratio_pos hp) (ratio_pos hq)) (ratio_pos hr)
    exact combine (ratio_pos hp) (ratio_pos hq) (ratio_pos hr)
      (weighted_sum hx lt left mid right pos u v w)

#print axioms three_primes
end ErdosWoods.Three.Benelux
