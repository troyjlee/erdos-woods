import Three.BeneluxQuotAdjacent

/-!
# A center factor in the endpoint multiplier

Every prime shared by V and s+1 divides the center X. The identity
2V+s = 2+s X² forces this prime to be 3 and forbids a shared factor 9.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

theorem centre_common {s x y V B : ℕ}
    (same : (x+1).primeFactors=(y+1).primeFactors)
    (mid : y+1=(x+1)*V) (id : 2*V+s = 2+s*(x+1)^2)
    (bp : 1 < B) (ds : B ∣ s+1) (dv : B ∣ V) :
    B=3 ∧ 3 ∣ x+1 := by
  have special (p : ℕ) (hp : p.Prime) (d : p ∣ B) : p=3 ∧ p ∣ x+1 := by
    have dx := Nat.dvd_of_mem_primeFactors (same.symm.subset
      (hp.mem_primeFactors (show p ∣ y+1 by rw [mid]; exact dvd_mul_of_dvd_right (d.trans dv) _) (by omega)))
    have h : p ∣ s*(x+1)^2 := dvd_mul_of_dvd_right (dx.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) _
    have e : p ∣ 3+s*(x+1)^2 := by
      rw [show 3+s*(x+1)^2 = 2*V+(s+1) by omega]
      exact dvd_add (dvd_mul_of_dvd_right (d.trans dv) _) (d.trans ds)
    have f := (Nat.dvd_add_iff_left h).mpr e
    exact ⟨((Nat.dvd_prime Nat.prime_three).mp f).resolve_left hp.ne_one,dx⟩
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (show B≠1 by omega)
  obtain ⟨rfl,dx⟩ := special p hp d
  refine ⟨?_,dx⟩
  have pow : B = 3^B.primeFactorsList.length :=
    Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (fun {q} hq dq => (special q hq dq).1)
  have lt : B.primeFactorsList.length < 2 := by
    by_contra! ge
    have db : 9 ∣ B := pow.symm ▸ (Nat.pow_dvd_pow 3 ge)
    have t : 9 ∣ s*(x+1)^2 := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd dx 2) _
    have u := db.trans dv
    have v := db.trans ds
    omega
  have one : B.primeFactorsList.length = 1 := by
    by_contra! ne
    rw [show B.primeFactorsList.length=0 by omega,pow_zero] at pow
    omega
  rwa [one,pow_one] at pow

theorem three_split_size {x y s U W A B : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : y = x*U) (r : y+2 = (x+2)*W)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*s)
    (split : s+1=3*(A*B)) (ua : A ∣ U) (wb : B ∣ W) (dx : 3 ∣ x+1) : s < 8*(x+1)^3 := by
  have e : 2*y = 2*x + x*(x+1)*(x+2)*s := by omega
  have f : 2*U = 2*(s+1) + x*(x+3)*s := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x)
    linarith only [e,l]
  have g : 2*W = 2*(s+1) + (x+2)*(x-1)*s := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x+2)
    have h := congrArg (fun a => (x+2)^2*a*s) (Nat.sub_add_cancel (by omega : 1 ≤ x))
    linarith only [e,r,h]
  have da := component_dvd (by rw [split]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _) ua f
  have db := component_dvd (by rw [split]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _) wb g
  have dy : A ∣ y := by rw [l]; exact dvd_mul_of_dvd_right ua _
  have dy' : B ∣ y+2 := by rw [r]; exact dvd_mul_of_dvd_right wb _
  have na : ¬3 ∣ A := by
    intro t
    have h := Nat.dvd_of_mem_primeFactors ((same 0 (by decide)).symm.subset
      (Nat.prime_three.mem_primeFactors (t.trans dy) (by omega)))
    omega
  have nb : ¬3 ∣ B := by
    intro t
    have h := Nat.dvd_of_mem_primeFactors ((same 2 (by decide)).symm.subset
      (Nat.prime_three.mem_primeFactors (t.trans dy') (by omega)))
    omega
  have a := component_short (by omega : 0 < y) (by omega : 0 < x)
    (same 0 (by decide)).symm.subset dy da na (by omega)
  have b := component_short (by omega : 0 < y+2) (by omega : 0 < x+2)
    (same 2 (by decide)).symm.subset dy' db nb (by omega)
  have small : s < 3*(x+1)^2 := by nlinarith only [split,Nat.mul_le_mul a b]
  have t : (x+1)^2 ≤ (x+1)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  omega

end ErdosWoods.Three.Benelux.Shared
