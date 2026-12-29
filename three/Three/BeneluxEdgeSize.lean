import Three.BeneluxEdgeSmall

/-!
# Two-sided exterior comparisons when the dividing entry has a small 2-part

Here both columns divide. For an even anchor z with 16 not dividing z,
a violation forces its exterior cofactor t to be 2 or 6. If 8 does not
divide z it must be 2. The compressed gap is at least t+25.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Descent
open Reduced Shared

private theorem cofactor {z w f H t : ℕ} (hz : 0 < z) (dv : z ∣ w)
    (even : 2 ∣ z) (small : ¬16 ∣ z) (hf : 0 < f) (adj : f=z+2 ∨ z=f+2)
    (ht : H*t=f) (odd : H.Coprime 2) (bad : oddGcd z w < H) :
    t=2 ∨ (t=6 ∧ 8 ∣ z) := by
  have e := Nat.prime_two.factorization_pos_of_dvd hz.ne' even
  have lo : z.factorization 2 < 4 := by
    by_contra! h
    exact small ((Nat.prime_two.pow_dvd_iff_le_factorization hz.ne').mpr h)
  have prod : 2^z.factorization 2 * oddGcd z w = z := by
    unfold oddGcd
    rw [Nat.gcd_eq_left dv]
    exact Nat.ordProj_mul_ordCompl_eq_self z 2
  have jum := jump (oddGcd_coprime hz) odd bad
  have et : 2 ∣ t := odd.symm.dvd_of_dvd_mul_left (by rw [ht];omega)
  have pos : 0 < t := Nat.pos_of_mul_pos_left (ht.symm ▸ hf : 0<H*t)
  have low := Nat.mul_le_mul_left H (show 2 ≤ t by omega)
  have tt : t < 8 := by
    by_contra! high
    have := Nat.mul_le_mul_left H high
    have u := Nat.mul_le_mul_right (oddGcd z w)
      (Nat.pow_le_pow_right (by decide : 0<2) (show z.factorization 2 ≤ 3 by omega))
    omega
  have four : 4 ∣ z := by
    apply (Nat.prime_two.pow_dvd_iff_le_factorization hz.ne').mpr (show 2 ≤ z.factorization 2 from ?_)
    by_contra! h
    rw [show z.factorization 2=1 by omega,pow_one] at prod
    omega
  have tn : ¬4 ∣ t := by
    intro d
    have := dvd_mul_of_dvd_right d H
    omega
  rcases (show t=2 ∨ t=6 by omega) with e|e
  · exact .inl e
  refine .inr ⟨e,?_⟩
  apply (Nat.prime_two.pow_dvd_iff_le_factorization hz.ne').mpr (show 3 ≤ z.factorization 2 from ?_)
  by_contra! h
  have u := Nat.mul_le_mul_right (oddGcd z w)
    (Nat.pow_le_pow_right (by decide : 0<2) (show z.factorization 2 ≤ 2 by omega))
  rw [e] at ht
  omega

theorem upper_even_gap {a b : ℕ} (ha : 1 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (l : a ∣ b) (r : a+1 ∣ b+1) (even : 2 ∣ a) (small : ¬16 ∣ a)
    (bad : oddGcd a b < upperG a b) :
    (upperLow a b=2 ∨ (upperLow a b=6 ∧ 8 ∣ a)) ∧
      a+2+25*upperG a b ≤ gap a b := by
  have fd : upperG a b * upperLow a b = a+2 := part_mul _ _
  have odd : (upperG a b).Coprime 2 := oddGcd_coprime (by omega)
  have t := cofactor (by omega) l even small (by omega) (.inl rfl) fd odd bad
  have big : 1 < gap a b := by
    have u := Nat.le_of_dvd (gap_pos lt) (show upperG a b ∣ gap a b from
      ⟨_,(upper_factor a b).symm⟩)
    have := jump (oddGcd_coprime (by omega : 0<a)) odd bad
    omega
  have j := upper_jump (by omega) lt left right l big
  have c := upper_centre lt
  have d := (high_support (by omega : 0<a) lt left).trans ((upper_move (by omega) lt).2)
  rw [base_of_divides l r (by omega),one_mul] at c d j
  have s := (steps lt).1
  unfold low at s
  rw [Nat.gcd_eq_left l,Nat.div_self (by omega),Nat.gcd_eq_left r] at s
  rw [←upper_factor a b] at s; rw [s] at d
  have h := c.twenty_five (by omega) r j (by rw [Nat.odd_iff];omega)
    (Nat.coprime_two_right.mp odd) d (t.imp_right And.left)
  refine ⟨t,?_⟩
  have z := Nat.mul_le_mul_left (upperG a b) h
  rw [mul_add,fd,upper_factor] at z
  omega

theorem lower_even_gap {a b : ℕ} (ha : 1 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (l : a ∣ b) (r : a+1 ∣ b+1) (small : ¬16 ∣ a+1)
    (bad : oddGcd (a+1) (b+1) < lowerG a b) :
    (lowerLow a b=2 ∨ (lowerLow a b=6 ∧ 8 ∣ a+1)) ∧
      a-1+25*lowerG a b ≤ gap a b := by
  have even : 2 ∣ a+1 := by
    by_contra ne
    have f : lowerG a b ≤ a-1 := Nat.le_of_dvd (by omega) (oddGcd_dvd _ _).1
    unfold oddGcd at bad
    rw [Nat.gcd_eq_left r,Nat.factorization_eq_zero_of_not_dvd ne,pow_zero,Nat.div_one] at bad
    omega
  have fd : lowerG a b * lowerLow a b = a-1 := part_mul _ _
  have odd : (lowerG a b).Coprime 2 := oddGcd_coprime (by omega)
  have t := cofactor (by omega) r even small (by omega : 0<a-1) (.inr (by omega)) fd odd bad
  have big : 1 < gap a b := by
    have u := Nat.le_of_dvd (gap_pos lt) (show lowerG a b ∣ gap a b from
      ⟨_,(lower_factor ha lt).symm⟩)
    have := jump (oddGcd_coprime (by omega : 0<a+1)) odd bad
    omega
  have j := lower_jump ha lt left right r big
  have c := lower_centre ha lt
  have d := (high_support (by omega : 0<a+1) (by omega : a+1 < b+1) right).trans
    ((lower_move ha lt).2)
  rw [base_of_divides l r (by omega),one_mul] at c d j
  have s := (steps lt).2
  unfold low at s
  rw [Nat.gcd_eq_left r,Nat.div_self (by omega),Nat.gcd_eq_left l] at s
  rw [←lower_factor ha lt] at s; rw [s] at d
  have h := c.twenty_five (by omega) l j (by rw [Nat.odd_iff];omega)
    (Nat.coprime_two_right.mp odd) d (t.imp_right And.left)
  refine ⟨t,?_⟩
  have z := Nat.mul_le_mul_left (lowerG a b) h
  rw [mul_add,fd,lower_factor ha lt] at z
  omega

#print axioms upper_even_gap
#print axioms lower_even_gap
end ErdosWoods.Three.Benelux.Descent
