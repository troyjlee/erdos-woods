import Three.BeneluxReverseCost

/-!
# Joint height from one cube, one fourth and three reverse squares

The simultaneous costs have powers five and seven on the two forward
columns. Together with the reverse square cost this yields a lower
height just larger than quadratic. Each forward cofactor also divides
a small power of its common part with the gcd of its column.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reverse

theorem cofactor {a b w n : ℕ} (ha : 0 < a)
    (back : a ∣ b^2) (n1 : 1 ≤ n) (eq : a^n = b*w) :
    w ∣ (w.gcd (a.gcd b))^(n+(n-1)) := by
  let g := a.gcd b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have base : a ∣ g^2 := by
    unfold g
    rw [← Nat.pow_gcd_pow]
    exact Nat.dvd_gcd (dvd_pow_self _ (by decide)) back
  rw [← Nat.pow_gcd_pow]
  apply Nat.dvd_gcd (dvd_pow_self _ (by omega))
  apply Nat.dvd_of_mul_dvd_mul_left hg
  have h := pow_dvd_pow_of_dvd base n
  rw [eq,← pow_mul, show 2*n = 1 + (n+(n-1)) by omega,pow_add,pow_one] at h
  exact (mul_dvd_mul (Nat.gcd_dvd_right a b) (dvd_refl w)).trans h

theorem joint_height {x y p q r : ℕ}
    (prod : p*q*r < 2*y)
    (first : x^2*y ≤ p^5) (second : x^3*y ≤ q^7) (third : 2*x ≤ r^2) :
    x^93 < 2^35*y^46 := by
  have a := Nat.pow_le_pow_left first 14
  have b := Nat.pow_le_pow_left second 10
  have c := Nat.pow_le_pow_left third 35
  apply Nat.lt_of_mul_lt_mul_right (a:=2^35*y^24)
  calc
    _ = (x^2*y)^14 * (x^3*y)^10 * (2*x)^35 := by ring
    _ ≤ (p^5)^14 * (q^7)^10 * (r^2)^35 := Nat.mul_le_mul (Nat.mul_le_mul a b) c
    _ = (p*q*r)^70 := by ring
    _ < (2*y)^70 := Nat.pow_lt_pow_left prod (by decide)
    _ = _ := by ring

theorem quadratic {x y : ℕ} (hx : 0 < x) (large : x^93 < 2^35*y^46) :
    x^2 < 2*y := by
  apply (Nat.pow_lt_pow_iff_left (by decide : 46 ≠ 0)).mp
  rw [←pow_mul,mul_pow]
  exact ((Nat.pow_le_pow_right hx (by decide : 2*46 ≤ 93)).trans_lt large).trans_le
    (Nat.mul_le_mul_right (y^46) (Nat.pow_le_pow_right (by decide) (by decide)))

/-- The exceptional cofactors in the separation-two case force a
small first cofactor, by the 225 possible divisors of 36^7. -/
theorem cofactor_table {a b : ℕ} (ha : a ∣ 28^5) (hb : b ∣ 36^7) (lo : 1000000 ≤ b)
    (dv : a ∣ b-6) : a ≤ 686 := by
  have test : ∀ i j : Fin 15, let m : ℕ := 2^i.val*3^j.val
      1000000 ≤ m → (28^5).gcd (m-6) ≤ 686 := by decide +kernel
  rw [show 36^7 = 2^14*3^14 by decide] at hb
  obtain ⟨r,s,hr,hs,rfl⟩ := Nat.dvd_mul.mp hb
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hr
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hs
  have pos := Nat.gcd_pos_of_pos_left (2^i*3^j-6) (by decide : 0 < 28^5)
  exact (Nat.le_of_dvd pos (Nat.dvd_gcd ha dv)).trans
    (test ⟨i,by omega⟩ ⟨j,by omega⟩ lo)

#print axioms cofactor
#print axioms joint_height
#print axioms cofactor_table
end ErdosWoods.Three.Benelux.Reverse
