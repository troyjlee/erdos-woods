import Three.BeneluxValCubic

/-!
# Sufficient prime valuations force a large smaller start

A third endpoint and central power suffice to bound s⁴. A fourth central
power supplies a further congruence, improving the bound to a fifth power.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace ErdosWoods.Three.Benelux.Shared.Val.Frame
variable {x y s U V W : ℕ} (F : Frame x y s U V W)
include F

theorem cubic_debt_one (e : (s+1)^3 ∣ U*W) (k : (s-2)^3 ∣ V) :
    debt s U V W = 1 := by
  have lo := F.lower
  have nt : ¬3 ∣ s+1 := by
    intro h
    have z : 3 ∣ U*W := (dvd_pow h (by decide : 3≠0)).trans e
    have m : 3 ∣ V := (dvd_pow (by omega : 3 ∣ s-2) (by decide : 3≠0)).trans k
    exact (Nat.prime_three.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left z F.coprime)) m
  have a := F.common_dvd dvd_rfl ((dvd_pow_self _ (by decide : 3≠0)).trans e) nt
  rw [debt,ends,Nat.gcd_eq_left a,Nat.gcd_eq_left e,center,Nat.gcd_eq_left k,
    Nat.div_self (by positivity),Nat.div_self (Nat.pow_pos (by omega)),one_mul]

theorem cubic_saturated (e : (s+1)^3 ∣ U*W) (k : (s-2)^3 ∣ V) :
    s^4 < 45*(x+1)^2 := by
  have lo := F.lower
  obtain ⟨m,_,a,b⟩ := F.debt_bound
  rw [F.cubic_debt_one e k] at a b
  have c : s ≤ 16*m+30*1 := Nat.le_of_dvd (by omega) a
  have d : 97*s ≤ 1600*m := by omega
  nlinarith only [Nat.mul_le_mul_left (s^3) d,b,sq_nonneg (x+1)]

/-- If an additional central power is available the quotient supplies
a second independent congruence modulo s−2. -/
theorem quartic_saturated (e : (s+1)^3 ∣ U*W) (k : (s-2)^4 ∣ V) :
    s^5 < 2333*(x+1)^2 := by
  have lo := F.lower
  obtain ⟨m,eq,a,b⟩ := F.debt_bound
  have z := F.cubic_debt_one e ((pow_dvd_pow (s-2) (by decide:3≤4)).trans k)
  rw [z] at a b eq
  obtain ⟨h,dh⟩ := a
  obtain ⟨q,dq⟩ := k
  have c : (s+1)^3*m = 1 + (s-2)*((5*s^2+s+23)*q) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < (s-2)^3 from Nat.pow_pos (by omega))
    rw [mul_one,T,dq] at eq
    linarith only [eq]
  have d : (s+1)^3 = 27+(s-2)*(s^2+5*s+13) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (by omega:2≤s)
    rw [show 2+n-2=n by omega]
    ring
  rw [d] at c
  have f : 54*h+(27*h+16*(s^2+5*s+13)*m)*(s-2) =
      826+(16*((5*s^2+s+23)*q))*(s-2) := by
    linarith only [dh,c,congrArg (· * h) (Nat.sub_add_cancel (by omega:2≤s))]
  have g := congrArg (· % (s-2)) f
  simp only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (show 826<s-2 by omega)] at g
  have hh : s-2 ≤ 54*h := by
    by_contra! hs
    rw [Nat.mod_eq_of_lt hs] at g
    omega
  have i : s-2+826 ≤ 54*h := by
    have t := Nat.mod_add_div (54*h) (s-2)
    have w := Nat.mul_le_mul_left (s-2) (Nat.div_pos hh (by omega))
    omega
  have j : s^2 ≤ 864*m := by
    nlinarith only [Nat.mul_le_mul_left s i,dh,lo,
      congrArg (s * ·) (Nat.sub_add_cancel (by omega : 2≤s))]
  nlinarith only [Nat.mul_le_mul_left (s^3) j,b,sq_nonneg (x+1)]

end ErdosWoods.Three.Benelux.Shared.Val.Frame
