import Three.Benelux

/-!
# Rational exponents at a decreasing prime valuation

Write a = g r and b = g s with g = gcd(a,b). For i ≤ n, the condition
b^i ∣ a^n gives s^i ∣ g^(n−i). Every divisor c of both r and b is
coprime to s and divides g, so c^(n−i) s^i also divides g^(n−i).
Matching supports provide a prime c whenever a does not divide b.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux

private theorem weighted_dvd {a b i n : ℕ} (le : i ≤ n) (cap : b^i ∣ a^n) :
    b^i ∣ (a.gcd b)^n := by
  rw [← Nat.pow_gcd_pow]
  exact Nat.dvd_gcd cap (pow_dvd_pow _ le)

theorem weighted_gcd {a b i n : ℕ} (ha : 0 < a) (le : i ≤ n) (cap : b^i ∣ a^n) :
    b^i ≤ (a.gcd b)^n :=
  Nat.le_of_dvd (Nat.pow_pos (Nat.gcd_pos_of_pos_left b ha)) (weighted_dvd le cap)

theorem weighted_loss_dvd {a b i n c : ℕ} (ha : 0 < a) (le : i ≤ n) (cap : b^i ∣ a^n)
    (drop : c ∣ a / a.gcd b) (share : c ∣ b) :
    c^(n-i) * b^i ∣ (a.gcd b)^n := by
  let g := a.gcd b
  have pg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have cg : c ∣ g := Nat.dvd_gcd (drop.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left a b))) share
  have gb : g^i * (b / g)^i = b^i := by rw [←mul_pow,Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)]
  have pow : g^i * g^(n-i) = g^n := by rw [← pow_add, Nat.add_sub_of_le le]
  have reduced : (b / g)^i ∣ g^(n-i) := by
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos pg (n:=i))
    rw [gb,pow]
    exact weighted_dvd le cap
  have cop := (Nat.coprime_div_gcd_div_gcd pg).of_dvd_left drop
  have full := ((cop.pow_left (n-i)).pow_right i).mul_dvd_of_dvd_of_dvd
    (pow_dvd_pow_of_dvd cg _) reduced
  have scaled := Nat.mul_dvd_mul_left (g^i) full
  rwa [mul_left_comm _ (c^(n-i)),gb,pow] at scaled

theorem weighted_loss {a b i n L : ℕ} (ha : 0 < a) (lt : a < b)
    (same : a.primeFactors = b.primeFactors) (miss : ¬ a ∣ b)
    (le : i ≤ n) (cap : b^i ∣ a^n) (low : ∀ p ∈ b.primeFactors, L ≤ p) :
    L^(n-i) * b^i ≤ (a.gcd b)^n := by
  have ne : a / a.gcd b ≠ 1 := by
    intro h
    have u := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
    rw [h, mul_one] at u
    exact miss (u ▸ Nat.gcd_dvd_right a b)
  obtain ⟨p,hp,drop⟩ := Nat.exists_prime_and_dvd ne
  have pa := drop.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left a b))
  have mem := same.subset (Nat.mem_primeFactors.mpr ⟨hp,pa,ha.ne'⟩)
  have dv := weighted_loss_dvd ha le cap drop (Nat.dvd_of_mem_primeFactors mem)
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (low p mem) _)).trans
    (Nat.le_of_dvd (Nat.pow_pos (Nat.gcd_pos_of_pos_right a (ha.trans lt))) dv)

#print axioms weighted_gcd
#print axioms weighted_loss
end ErdosWoods.Three.Benelux
