import Mathlib.Tactic.LinearCombination
import Three.BeneluxReducedOffsets
import Mathlib.Data.Int.ModEq

/-!
# Squared exterior congruences

For the upper exterior primes a²+4(a+1) is zero to second order.
For the lower primes use (a+1)²-4a. A single calculation transports
both identities through arbitrary powers in lowest terms.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Reduced

private theorem cancel {M : ℕ} {L T : ℤ} (co : M.Coprime L.natAbs)
    (h : (M:ℤ) ∣ L*T) : (M:ℤ) ∣ T := by
  rw [Int.natCast_dvd,Int.natAbs_mul] at h
  exact Int.natCast_dvd.mpr (co.dvd_of_dvd_mul_left h)

private theorem transport {M : ℕ} {x y c d q u v w z G H : ℤ} {n k : ℕ}
    (hx : q*c ≡ x [ZMOD (M:ℤ)]) (hy : q*d ≡ y [ZMOD (M:ℤ)])
    (ex : G*u=x^(n+k)) (ey : G*v=y^n) (ec : H*w=c^(n+k)) (ed : H*z=d^n)
    (cop : M.Coprime (G*H).natAbs) :
    q^k*w*v ≡ u*z [ZMOD (M:ℤ)] := by
  have p : q^k*c^(n+k)*y^n ≡ x^(n+k)*d^n [ZMOD (M:ℤ)] := by
    calc q^k*c^(n+k)*y^n ≡ q^k*c^(n+k)*(q*d)^n [ZMOD (M:ℤ)] :=
            (hy.pow n).symm.mul_left _
         _ = (q*c)^(n+k)*d^n := by rw [mul_pow, mul_pow,pow_add q]; ring
         _ ≡ x^(n+k)*d^n [ZMOD (M:ℤ)] := (hx.pow _).mul_right _
  rw [←ex,←ey,←ec,←ed] at p
  apply Int.modEq_iff_dvd.mpr
  apply cancel cop
  convert Int.modEq_iff_dvd.mp p using 1
  ring

/-- The generic second-order identity with roots q = ±2. -/
private theorem tangent {M : ℕ} {x y c d q u v w z G H : ℤ} {n k : ℕ}
    (rx : q ≡ x [ZMOD (M:ℤ)]) (ry : q ≡ y [ZMOD (M:ℤ)])
    (hx : 2*q*c ≡ x^2 [ZMOD ((M^2:ℕ):ℤ)]) (hy : 2*q*d ≡ y^2 [ZMOD ((M^2:ℕ):ℤ)])
    (ex : G*u=x^(n+(k+1))) (ey : G*v=y^n) (ec : H*w=c^(n+(k+1))) (ed : H*z=d^n)
    (cg : M.Coprime G.natAbs) (ch : M.Coprime H.natAbs)
    (cv : M.Coprime v.natAbs) (cq : M.Coprime q.natAbs) (ct : M.Coprime 2) (even : q=2*(q/2)) :
    ((M^2:ℕ):ℤ) ∣ u*z - 2^k*w*v - q^k*(q/2)*v*z := by
  have l : q^(k+1)*1*v ≡ u*1 [ZMOD (M:ℤ)] :=
    transport (by simpa using rx : q*(1:ℤ) ≡ x [ZMOD (M:ℤ)])
      (by simpa using ry : q*(1:ℤ) ≡ y [ZMOD (M:ℤ)])
      ex ey (by simp : (1:ℤ)*1=1^(n+(k+1))) (by simp) (by simpa using cg)
  simp only [mul_one] at l
  have hd := pow_dvd_pow_of_dvd (Int.modEq_iff_dvd.mp l) 2
  have s : (2*q)^(k+1)*w*v^2 ≡ u^2*z [ZMOD ((M^2:ℕ):ℤ)] := by
    apply transport hx hy (G:=G^2) (H:=H) (n:=n)
    · rw [←mul_pow, ex, ←pow_mul, ←pow_mul, mul_comm _ 2]
    · rw [←mul_pow, ey, ←pow_mul, ←pow_mul, mul_comm _ 2]
    · exact ec
    · exact ed
    · rw [Int.natAbs_mul,Int.natAbs_pow]
      exact ((cg.pow_right _).mul_right ch).pow_left _
  have e := dvd_sub (dvd_mul_of_dvd_left hd z) (Int.modEq_iff_dvd.mp s)
  rw [Int.natCast_pow]
  have factor : (M^2).Coprime ((-2:ℤ)*q^(k+1)*v).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow]
    exact ((ct.mul_right (cq.pow_right _)).mul_right cv).pow_left _
  rw [← Int.natCast_pow]
  apply cancel factor
  rw [Int.natCast_pow]
  convert e using 1
  rw [mul_pow, pow_succ 2, pow_succ q]
  linear_combination (-((q^k)^2)*q*v^2*z) * even

private theorem rise {M x y c d : ℕ} (n k : ℕ) {q : ℤ}
    (rx : (M:ℤ) ∣ (x:ℤ)-q) (ry : (M:ℤ) ∣ (y:ℤ)-q)
    (ex : (x:ℤ)^2 - 2*q*(c:ℤ) = ((x:ℤ)-q)^2)
    (ey : (y:ℤ)^2 - 2*q*(d:ℤ) = ((y:ℤ)-q)^2)
    (cy : M.Coprime y) (cd : M.Coprime d) (ct : M.Coprime 2)
    (hq : q.natAbs = 2) (even : q=2*(q/2)) :
    let m := n + (k+1)
    let u := low (x^m) (y^n)
    let v := high (x^m) (y^n)
    let w := low (c^m) (d^n)
    let z := high (c^m) (d^n)
    ((M^2:ℕ):ℤ) ∣ (u:ℤ)*z - 2^k*w*v - q^k*(q/2)*v*z := by
  intro m u v w z
  apply tangent (G:=((x^m).gcd (y^n):ℤ)) (H:=((c^m).gcd (d^n):ℤ))
    (c:=(c:ℤ)) (d:=(d:ℤ)) (n:=n) (Int.modEq_iff_dvd.mpr rx) (Int.modEq_iff_dvd.mpr ry)
  · rw [Int.modEq_iff_dvd,ex,Int.natCast_pow]
    exact pow_dvd_pow_of_dvd rx _
  · rw [Int.modEq_iff_dvd,ey,Int.natCast_pow]
    exact pow_dvd_pow_of_dvd ry _
  · exact_mod_cast low_mul (x^m) (y^n)
  · exact_mod_cast high_mul (x^m) (y^n)
  · exact_mod_cast low_mul (c^m) (d^n)
  · exact_mod_cast high_mul (c^m) (d^n)
  · rw [Int.natAbs_natCast]
    exact (cy.pow_right _).of_dvd_right (Nat.gcd_dvd_right _ _)
  · rw [Int.natAbs_natCast]
    exact (cd.pow_right _).of_dvd_right (Nat.gcd_dvd_right _ _)
  · rw [Int.natAbs_natCast]
    exact (cy.pow_right _).of_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
  · rwa [hq]
  · exact ct
  · exact even

def upper_form (a b n k : ℕ) : ℤ :=
  let m := n + (k+1)
  let u := low (a^m) (b^n)
  let v := high (a^m) (b^n)
  let w := low ((a+1)^m) ((b+1)^n)
  let z := high ((a+1)^m) ((b+1)^n)
  (u:ℤ)*z - 2^k*w*v + (-2)^k*v*z

def lower_form (a b n k : ℕ) : ℤ :=
  let m := n + (k+1)
  let u := low (a^m) (b^n)
  let v := high (a^m) (b^n)
  let w := low ((a+1)^m) ((b+1)^n)
  let z := high ((a+1)^m) ((b+1)^n)
  (w:ℤ)*v - 2^k*u*z - 2^k*z*v

private theorem even_prod (b : ℕ) : 2 ∣ b*(b+1) := by
  by_cases h : 2 ∣ b
  · exact dvd_mul_of_dvd_left h _
  exact dvd_mul_of_dvd_right (by omega) _

/-- Every odd common divisor of the two upper neighbours contributes
its full square, with all prime powers retained. -/
theorem upper_of_dvd {a b M : ℕ} (odd : M.Coprime 2)
    (hx : M ∣ a+2) (hy : M ∣ b+2) (n k : ℕ) :
    M^2 ∣ (upper_form a b n k).natAbs := by
  have cy : M.Coprime b := by
    apply Nat.dvd_one.mp
    have d : M.gcd b ∣ 2 := by
      simpa using Nat.dvd_sub ((Nat.gcd_dvd_left M b).trans hy) (Nat.gcd_dvd_right _ _)
    exact (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) d).trans (by rw [odd.gcd_eq_one])
  have cd : M.Coprime (b+1) :=
    Nat.Coprime.of_dvd_left hy (show (b+2).Coprime (b+1) by
      rw [Nat.coprime_comm]; exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _))
  have x : (M:ℤ) ∣ (a:ℤ)-(-2) := by rw [sub_neg_eq_add];exact_mod_cast hx
  have y : (M:ℤ) ∣ (b:ℤ)-(-2) := by rw [sub_neg_eq_add];exact_mod_cast hy
  have h := rise (c:=a+1) (d:=b+1) n k x y (by push_cast; ring) (by push_cast; ring)
    cy cd odd rfl (by decide)
  apply Int.natCast_dvd.mp
  unfold upper_form
  simp only [show (-2:ℤ)/2 = -1 by decide,mul_neg_one,neg_mul,sub_neg_eq_add] at h
  exact h

/-- The analogous result for both lower neighbours. -/
theorem lower_of_dvd {a b M : ℕ} (odd : M.Coprime 2)
    (hx : a ≡ 1 [MOD M]) (hy : b ≡ 1 [MOD M]) (n k : ℕ) :
    M^2 ∣ (lower_form a b n k).natAbs := by
  have cop {t d : ℕ} (e : t ≡ d [MOD M]) (c : M.Coprime d) : M.Coprime t := by
    have h : M.gcd t ∣ d := Nat.modEq_zero_iff_dvd.mp
      ((e.of_dvd (Nat.gcd_dvd_left M t)).symm.trans (Nat.modEq_zero_iff_dvd.mpr
        (Nat.gcd_dvd_right _ _)))
    exact Nat.eq_one_of_dvd_coprimes c (Nat.gcd_dvd_left _ _) h
  have x : (M:ℤ) ∣ ((a+1:ℕ):ℤ)-2 :=
    Int.modEq_iff_dvd.mp (by exact_mod_cast (show 2 ≡ a+1 [MOD M] from (hx.add_right 1).symm))
  have y : (M:ℤ) ∣ ((b+1:ℕ):ℤ)-2 :=
    Int.modEq_iff_dvd.mp (by exact_mod_cast (show 2 ≡ b+1 [MOD M] from (hy.add_right 1).symm))
  have h := rise (c:=a) (d:=b) n k x y (by push_cast; ring) (by push_cast; ring)
    (cop (hy.add_right 1) odd) (cop hy (Nat.coprime_one_right _)) odd rfl (by decide)
  apply Int.natCast_dvd.mp
  unfold lower_form
  simp only [show (2:ℤ)/2=1 by decide,mul_one] at h
  exact h

/-- Upper exterior square divisibility, with m = n+k+1. -/
theorem upper_square {a b : ℕ} (lt : a < b) (n k : ℕ) :
    upper a b ^ 2 ∣ (upper_form a b n k).natAbs := by
  have cp : (upper a b).Coprime (b*(b+1)) :=
    ((cop_fresh a b).of_dvd_right (Nat.gcd_dvd_left _ _)).symm
  exact upper_of_dvd (cp.of_dvd_right (even_prod _)) (upper_signs lt).x₂
    (upper_signs lt).y₂ n k

/-- Lower exterior square divisibility, with m = n+k+1. -/
theorem lower_square {a b : ℕ} (ha : 0 < a) (lt : a < b) (n k : ℕ) :
    lower a b ^ 2 ∣ (lower_form a b n k).natAbs := by
  have cp : (lower a b).Coprime (b*(b+1)) :=
    ((cop_fresh a b).of_dvd_right (Nat.gcd_dvd_left _ _)).symm
  exact lower_of_dvd (cp.of_dvd_right (even_prod _)) (lower_signs ha lt).x₁
    (lower_signs ha lt).y₁ n k

#print axioms upper_of_dvd
#print axioms lower_of_dvd
#print axioms upper_square
#print axioms lower_square
end ErdosWoods.Three.Benelux.Reduced
