import Three.BeneluxReducedSquare

/-!
# Nonvanishing and tests for the exterior squares

A vanishing bilinear expression forces one reduced denominator to
be one and the other to divide 2^k. Thus a single nontrivial
denominator often certifies nonvanishing.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reduced

private theorem vanish {U V W Z P : ℕ} {t : ℤ} (cp : U.Coprime V) (cp' : W.Coprime Z)
    (dis : V.Coprime Z) (h : (U:ℤ)*Z - P*W*V + t*V*Z = 0) :
    V = 1 ∧ Z ∣ P := by
  have dv : V ∣ U*Z := Int.natCast_dvd_natCast.mp (by
    push_cast
    exact ⟨(P:ℤ)*W-t*Z,by linarith⟩)
  have dz : Z ∣ P*W*V := Int.natCast_dvd_natCast.mp (by
    push_cast
    exact ⟨(U:ℤ)+t*V,by linarith⟩)
  have e : V = 1 :=
    (Nat.gcd_eq_left dv).symm.trans (cp.symm.mul_right dis).gcd_eq_one
  exact ⟨e,cp'.symm.dvd_of_dvd_mul_right (dis.symm.dvd_of_dvd_mul_right dz)⟩

private theorem denominators (a b m n : ℕ) :
    (high (a^m) (b^n)).Coprime (high ((a+1)^m) ((b+1)^n)) := by
  have h := ((show b.Coprime (b+1) by simp).pow_left n).pow_right n
  exact Nat.Coprime.of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)) h

theorem upper_zero {a b n k : ℕ} (lt : a < b) (zero : upper_form a b n k = 0) :
    b^n ∣ a^(n+(k+1)) ∧ (b+1)^n ∣ 2^k*(a+1)^(n+(k+1)) := by
  let m := n+(k+1)
  have cp (x y : ℕ) (hy : 0 < y) : (low (x^m) (y^n)).Coprime (high (x^m) (y^n)) :=
    Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ (by positivity))
  have e := vanish (P:=2^k) (t:=(-2)^k) (cp a b (by omega)) (cp (a+1) (b+1) (by omega))
    (denominators _ _ _ _) (by push_cast; exact zero)
  have t := high_mul (a^m) (b^n)
  rw [e.1,mul_one] at t
  refine ⟨t ▸ Nat.gcd_dvd_left (a^m) (b^n),?_⟩
  have f := mul_dvd_mul (Nat.gcd_dvd_left ((a+1)^m) ((b+1)^n)) e.2
  rw [high_mul,mul_comm _ (2^k)] at f
  exact f

theorem lower_zero {a b n k : ℕ} (lt : a < b) (zero : lower_form a b n k = 0) :
    (b+1)^n ∣ (a+1)^(n+(k+1)) ∧ b^n ∣ 2^k*a^(n+(k+1)) := by
  let m := n+(k+1)
  have cp (x y : ℕ) (hy : 0 < y) : (low (x^m) (y^n)).Coprime (high (x^m) (y^n)) :=
    Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ (by positivity))
  have e := vanish (P:=2^k) (t:=-(2^k)) (cp (a+1) (b+1) (by omega)) (cp a b (by omega))
    (denominators _ _ _ _).symm (by
      push_cast
      simp only [neg_mul,←sub_eq_add_neg]
      exact zero)
  have t := high_mul ((a+1)^m) ((b+1)^n)
  rw [e.1,mul_one] at t
  refine ⟨t ▸ Nat.gcd_dvd_left ((a+1)^m) ((b+1)^n),?_⟩
  have f := mul_dvd_mul (Nat.gcd_dvd_left (a^m) (b^n)) e.2
  rw [high_mul,mul_comm _ (2^k)] at f
  exact f

theorem upper_squared_test {a b n k : ℕ} (lt : a < b)
    (miss : ¬(b^n ∣ a^(n+(k+1)) ∧ (b+1)^n ∣ 2^k*(a+1)^(n+(k+1))))
    (small : (upper_form a b n k).natAbs ≤ oddRad b ^ 2) :
    (fresh a b).gcd (b+2) ≤ oddRad b := by
  have pos := Int.natAbs_pos.mpr (fun h => miss (upper_zero lt h))
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    ((Nat.le_of_dvd pos (upper_square lt n k)).trans small)

theorem lower_squared_test {a b n k : ℕ} (ha : 0 < a) (lt : a < b)
    (miss : ¬((b+1)^n ∣ (a+1)^(n+(k+1)) ∧ b^n ∣ 2^k*a^(n+(k+1))))
    (small : (lower_form a b n k).natAbs ≤ oddRad (b+1) ^ 2) :
    (fresh a b).gcd (b-1) ≤ oddRad (b+1) := by
  have pos := Int.natAbs_pos.mpr (fun h => miss (lower_zero lt h))
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    ((Nat.le_of_dvd pos (lower_square ha lt n k)).trans small)

#print axioms upper_squared_test
#print axioms lower_squared_test
end ErdosWoods.Three.Benelux.Reduced
