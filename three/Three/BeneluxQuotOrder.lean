import Three.BeneluxQuotFree

/-!
# The period obstruction with three columns

If 3 A B = s+1 and the orders of A and B modulo s divide k and l,
then the order of 3 divides their least common multiple. A large
multiplier is therefore incompatible with a center of order n
when both gcd(n,k) and gcd(n,l) divide three.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

private theorem combined_gcd {k l n : ℕ} (kp : 0 < k) (lp : 0 < l) (np : 0 < n)
    (hk : k.gcd n ∣ 3) (hl : l.gcd n ∣ 3) : (k.lcm l).gcd n ∣ 3 := by
  have h1 := (Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_right k np).ne' (by decide)).mpr hk
  have h2 := (Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_right l np).ne' (by decide)).mpr hl
  rw [Nat.factorization_gcd kp.ne' np.ne'] at h1
  rw [Nat.factorization_gcd lp.ne' np.ne'] at h2
  apply (Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_right _ np).ne' (by decide)).mp
  rw [Nat.factorization_gcd (Nat.lcm_ne_zero kp.ne' lp.ne') np.ne', Nat.factorization_lcm kp.ne' lp.ne']
  intro p
  specialize h1 p
  specialize h2 p
  simp only [Finsupp.inf_apply,Finsupp.sup_apply] at *
  omega

theorem centre_period {A B s k l n : ℕ} (kp : 0 < k) (lp : 0 < l) (np : 0 < n)
    (hk : k.gcd n ∣ 3) (hl : l.gcd n ∣ 3) (split : s+1 = 3*(A*B))
    (ma : A^k ≡ 1 [MOD s]) (mb : B^l ≡ 1 [MOD s]) (mc : s ∣ 2*(3^n-1)) :
    s ≤ 52 := by
  let t := k.lcm l
  have ea : A^t ≡ 1 [MOD s] := by
    obtain ⟨a,h⟩ := Nat.dvd_lcm_left k l
    rw [show t=k*a from h,pow_mul]
    simpa only [one_pow] using ma.pow a
  have eb : B^t ≡ 1 [MOD s] := by
    obtain ⟨a,h⟩ := Nat.dvd_lcm_right k l
    rw [show t=l*a from h,pow_mul]
    simpa only [one_pow] using mb.pow a
  have inv : 3*(A*B) ≡ 1 [MOD s] := by
    rw [← split]
    exact ((Nat.modEq_iff_dvd' (by omega : 1 ≤ s+1)).mpr (by simp)).symm
  have e := inv.pow t
  rw [one_pow,mul_pow,mul_pow] at e
  have f := (ea.mul eb).mul_left (3^t)
  rw [one_mul,mul_one] at f
  have d := (Nat.modEq_iff_dvd' (by exact Nat.pow_pos (by decide) : 1 ≤ 3^t)).mp (f.symm.trans e).symm
  have u := Nat.dvd_gcd (dvd_mul_of_dvd_right d 2) mc
  rw [Nat.gcd_mul_left,Nat.pow_sub_one_gcd_pow_sub_one] at u
  have dn : t.gcd n ∣ 3 := combined_gcd kp lp np hk hl
  have v : 0 < t.gcd n := Nat.gcd_pos_of_pos_right _ np
  have w := Nat.le_of_dvd (show 0 < 2*(3^(t.gcd n)-1) from
    Nat.mul_pos (by decide) (Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) v.ne'))) u
  have z := Nat.pow_le_pow_right (show 0 < 3 by decide) (Nat.le_of_dvd (by decide) dn)
  omega

end ErdosWoods.Three.Benelux.Shared
