import Three.BeneluxCubicCaps
import Mathlib.Data.Nat.ModEq

/-!
# The cubic remainder at decreased prime valuations

Dividing out the column gcd in the remainder identity gives a congruence
at each prime whose valuation goes down. In the exceptional case n = 8
the identity gains a common factor, giving a different congruence.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.CubicCaps

private theorem column {A B L R : ℕ} (d : ℕ) (ha : 0 < A)
    (h : ∃ i j k l : ℕ, B^(d+1)*L+A*(A^d*i+B^d*j) = B^(d+1)*R+A*(A^d*k+B^d*l)) :
    L ≡ R [MOD A / A.gcd B] := by
  obtain ⟨i,j,k,l,h⟩ := h
  let u := A.gcd B
  let r := A / u
  let s := B / u
  have pu : 0 < u := Nat.gcd_pos_of_pos_left _ ha
  have ua : u*r = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left A B)
  have ub : u*s = B := Nat.mul_div_cancel' (Nat.gcd_dvd_right A B)
  have h₁ : s^(d+1)*L+r*(r^d*i+s^d*j) = s^(d+1)*R+r*(r^d*k+s^d*l) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos pu (n := d+1))
    rw [←ua, ←ub] at h
    simp only [mul_pow, pow_succ] at h ⊢
    nlinarith only [h]
  apply Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_div_gcd_div_gcd pu).pow_right (d+1))
  change (s^(d+1)*L)%r = (s^(d+1)*R)%r
  rw [← Nat.add_mul_mod_self_left _ r (r^d*i+s^d*j), h₁, Nat.add_mul_mod_self_left]

/-- Exact conditions on the two smaller gcd quotients. -/
theorem quotient_congruences {a b n : ℕ} (ha : 0 < a)
    (h : n*(b*(b+1))^2 + 15*a^2*b^2 + a^6 =
      (18*a+9)*b^3 + (12*a+8)*b^2 + (6*a^5+15*a^4+20*a^3)*b) :
    n*(b+1)^2 ≡ 9*b+8 [MOD a/a.gcd b] ∧
    n*(b+1)^2+n+9*(b+1) ≡ 8+2*n*(b+1) [MOD (a+1)/(a+1).gcd (b+1)] := by
  constructor
  · apply column 1 ha
    exact ⟨15*b^2+a^4, 0, 0, (18*b+12)*b+6*a^4+15*a^3+20*a^2, by simp only [show 1+1=2 from rfl]; nlinarith only [h]⟩
  · apply column 1 (Nat.succ_pos a)
    exact ⟨15*(b+1)^2+(a+1)^4, 12*(b+1)+15*(a+1)^3, 0,
      18*(b+1)^2+6*(a+1)^4+20*(a+1)^2, by simp only [Nat.succ_eq_add_one, show 1+1=2 from rfl]; nlinarith only [h]⟩

private theorem eight {a b : ℕ} (ha : 0 < a)
    (h : 8*(b*(b+1))^2 + 15*a^2*b^2 + a^6 =
      (18*a+9)*b^3 + (12*a+8)*b^2 + (6*a^5+15*a^4+20*a^3)*b) :
    8*b+7 ≡ 0 [MOD a/a.gcd b] ∧
    8*(b+1) ≡ 7 [MOD (a+1)/(a+1).gcd (b+1)] := by
  constructor
  · apply column 2 ha
    exact ⟨a^3, 15*a, (6*a^2+15*a+20)*b, 18*b+12, by simp only [show 2+1=3 from rfl]; nlinarith only [h]⟩
  · apply column 2 (Nat.succ_pos a)
    exact ⟨(a+1)^3+15*(a+1)*(b+1), 15*(a+1)+12,
      (6*(a+1)^2+20)*(b+1), 18*(b+1), by simp only [Nat.succ_eq_add_one, show 2+1=3 from rfl]; nlinarith only [h]⟩

/-- The part of the smaller gcd quotient still visible in the larger entry. -/
def dropPart (a b : ℕ) := Nat.gcd (a / a.gcd b) b

theorem dropPart_two {a b : ℕ} (ha : 0 < a) (same : a.primeFactors = b.primeFactors)
    (miss : ¬a ∣ b) : 2 ≤ dropPart a b := by
  have ne : a / a.gcd b ≠ 1 := by
    intro h
    have u := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
    rw [h, mul_one] at u
    exact miss (u ▸ Nat.gcd_dvd_right a b)
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd ne
  have pa := hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left a b))
  have pb := Nat.dvd_of_mem_primeFactors (same.subset
    (Nat.mem_primeFactors.mpr ⟨hp, pa, ha.ne'⟩))
  have bp : 0 < b := Nat.pos_of_ne_zero (fun h => miss (by simp [h]))
  exact hp.two_le.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ bp) (Nat.dvd_gcd hd pb))

theorem drop_condition {a b n : ℕ} (ha : 0 < a)
    (h : n*(b*(b+1))^2 + 15*a^2*b^2 + a^6 =
      (18*a+9)*b^3 + (12*a+8)*b^2 + (6*a^5+15*a^4+20*a^3)*b) :
    n ≡ 8 [MOD dropPart a b * dropPart (a+1) (b+1)] ∧
    (n = 8 → dropPart a b * dropPart (a+1) (b+1) ∣ 7) := by
  have cp : (dropPart a b).Coprime (dropPart (a+1) (b+1)) :=
    Nat.Coprime.of_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _))
  have x : b ≡ 0 [MOD dropPart a b] := Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_right _ _)
  have y : b+1 ≡ 0 [MOD dropPart (a+1) (b+1)] :=
    Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_right _ _)
  obtain ⟨l,r⟩ := quotient_congruences ha h
  constructor
  · apply (Nat.modEq_and_modEq_iff_modEq_mul cp).mp
    constructor
    · simpa using ((((x.add_right 1).pow 2).mul_left n).symm.trans
        (l.of_dvd (Nat.gcd_dvd_left _ _))).trans ((x.mul_left 9).add_right 8)
    · simpa using (((((y.pow 2).mul_left n).add_right n).add (y.mul_left 9)).symm.trans
        (r.of_dvd (Nat.gcd_dvd_left _ _))).trans ((y.mul_left (2*n)).add_left 8)
  · rintro rfl
    obtain ⟨l',r'⟩ := eight ha h
    apply cp.mul_dvd_of_dvd_of_dvd
    · apply Nat.modEq_zero_iff_dvd.mp
      simpa using ((x.mul_left 8).add_right 7).symm.trans (l'.of_dvd (Nat.gcd_dvd_left _ _))
    · apply Nat.modEq_zero_iff_dvd.mp
      simpa [dropPart] using (r'.of_dvd (Nat.gcd_dvd_left _ _)).symm.trans (y.mul_left 8)

/-- The remainder must lie at least the product of the two drop parts away
from 8. In particular n=8 cannot occur, even if both drops are very small. -/
theorem drop_gap {a b n : ℕ} (ha : 0 < a)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (miss : ¬a ∣ b) (miss' : ¬a+1 ∣ b+1)
    (h : n*(b*(b+1))^2 + 15*a^2*b^2 + a^6 =
      (18*a+9)*b^3 + (12*a+8)*b^2 + (6*a^5+15*a^4+20*a^3)*b) :
    n + dropPart a b * dropPart (a+1) (b+1) ≤ 8 ∨
    8 + dropPart a b * dropPart (a+1) (b+1) ≤ n := by
  have x := dropPart_two ha left miss
  have y : 2 ≤ dropPart (a+1) (b+1) := dropPart_two (Nat.succ_pos a) right miss'
  obtain ⟨m,e⟩ := drop_condition ha h
  rcases lt_trichotomy n 8 with l|l|l
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt l) ((Nat.modEq_iff_dvd' l.le).mp m)
    omega
  · have eq := (show Nat.Prime 7 by decide).eq_one_or_self_of_dvd _ (e l)
    have xy := Nat.mul_le_mul x y
    have hx := (show Nat.Prime 7 by decide).eq_one_or_self_of_dvd (dropPart a b)
      ((dvd_mul_right _ _).trans (e l))
    have h' := Nat.mul_le_mul_left (dropPart a b) y
    omega
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt l) ((Nat.modEq_iff_dvd' l.le).mp m.symm)
    omega

/-- In the two nondividing columns the only small remainder is 2.
It requires one column to lose powers of 2 and the other powers of 3. -/
theorem alternatives {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (miss : ¬a ∣ b) (miss' : ¬a+1 ∣ b+1)
    (cap : b ∣ a^3) (cap' : b+1 ∣ (a+1)^3) :
    ∃ n : ℕ, (14 ≤ n ∨ n = 2 ∧ dropPart a b * dropPart (a+1) (b+1) = 6) ∧
      n*(b*(b+1))^2 + 15*a^2*b^2 + a^6 =
      (18*a+9)*b^3 + (12*a+8)*b^2 + (6*a^5+15*a^4+20*a^3)*b := by
  obtain ⟨n,hn,eq⟩ := remainder ha lt cap cap'
  have x := dropPart_two ha left miss
  have y : 2 ≤ dropPart (a+1) (b+1) := dropPart_two (Nat.succ_pos a) right miss'
  have cp : (dropPart a b).Coprime (dropPart (a+1) (b+1)) :=
    Nat.Coprime.of_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _))
  have xy : 6 ≤ dropPart a b * dropPart (a+1) (b+1) := by
    by_cases h : 3 ≤ dropPart a b
    · exact Nat.mul_le_mul h y
    by_cases h' : 3 ≤ dropPart (a+1) (b+1)
    · exact Nat.mul_le_mul x h'
    rw [show dropPart a b=2 by omega, show dropPart (a+1) (b+1)=2 by omega] at cp
    exact False.elim ((by decide : ¬Nat.Coprime 2 2) cp)
  have := drop_gap ha left right miss miss' eq
  exact ⟨n, by omega, eq⟩

#print axioms quotient_congruences
#print axioms drop_gap
#print axioms alternatives

end ErdosWoods.Three.Benelux.CubicCaps
