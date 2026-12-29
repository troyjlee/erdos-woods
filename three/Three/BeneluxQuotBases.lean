import Three.BeneluxQuotSplit

/-!
# An arbitrary factor splitting of the endpoint multiplier

Whenever s+1 = A B, A divides U and B divides W, each prime of one of
the factors is supported on the corresponding input endpoint. At most
one factor can contain the prime 3. This gives a cubic bound on s even
without assuming that either factor is a prime power.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace ErdosWoods.Three.Benelux.Shared

private theorem component_dvd {A U s x t : ℕ} (ds : A ∣ s+1) (du : A ∣ U)
    (id : 2*U = 2*(s+1)+x*t*s) : A ∣ x*t := by
  have cs : A.Coprime s := Nat.Coprime.coprime_dvd_left ds (by simp)
  have h := dvd_mul_of_dvd_right du 2
  rw [id,←Nat.dvd_add_iff_right (dvd_mul_of_dvd_right ds 2)] at h
  exact cs.dvd_of_dvd_mul_right h

private theorem component_short {A y x t : ℕ} (yp : 0 < y) (xp : 0 < x)
    (same : y.primeFactors ⊆ x.primeFactors) (dy : A ∣ y)
    (d : A ∣ x*t) (nt : ¬3 ∣ A) (dist : t=x+3 ∨ x=t+3) : A ≤ x := by
  have cop : A.Coprime t := by
    apply Nat.coprime_of_dvd
    intro p hp dp dt
    have dx := Nat.dvd_of_mem_primeFactors (same (hp.mem_primeFactors (dp.trans dy) yp.ne'))
    have dv : p ∣ 3 := by
      rcases dist with h|h
      · exact (Nat.dvd_add_iff_right dx).mpr (h ▸ dt)
      exact (Nat.dvd_add_iff_right dt).mpr (h ▸ dx)
    have e : p = 3 := ((Nat.dvd_prime Nat.prime_three).mp dv).resolve_left hp.ne_one
    exact nt (e ▸ dp)
  exact Nat.le_of_dvd xp (cop.dvd_of_dvd_mul_right d)

/-- A cubic upper bound when s+1 divides the product of the endpoints'
quotients with the indicated coprime splitting. -/
theorem split_bound {x y s U W A B : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : y = x*U) (r : y+2 = (x+2)*W)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*s)
    (split : s+1=A*B) (ua : A ∣ U) (wb : B ∣ W) : s < 8*(x+1)^3 := by
  have e : 2*y = 2*x + x*(x+1)*(x+2)*s := by omega
  have f : 2*U = 2*(s+1) + x*(x+3)*s := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x)
    linarith only [e,l]
  have g : 2*W = 2*(s+1) + (x+2)*(x-1)*s := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x+2)
    have h := congrArg (fun a => (x+2)^2*a*s) (Nat.sub_add_cancel (by omega : 1 ≤ x))
    linarith only [e,r,h]
  have da := component_dvd (by rw [split]; exact dvd_mul_right _ _) ua f
  have db := component_dvd (by rw [split]; exact dvd_mul_left _ _) wb g
  suffices A*B ≤ (2*(x+1))^3 by rw [mul_pow] at this; omega
  by_cases ha : 3 ∣ A
  · have hb : ¬3 ∣ B := by
      intro h
      have dx := Nat.dvd_of_mem_primeFactors ((same 0 (by decide)).symm.subset
        (Nat.prime_three.mem_primeFactors (show 3 ∣ y by rw [l];exact dvd_mul_of_dvd_right (ha.trans ua) _) (by omega)))
      have dx' := Nat.dvd_of_mem_primeFactors ((same 2 (by decide)).symm.subset
        (Nat.prime_three.mem_primeFactors (show 3 ∣ y+2 by rw [r];exact dvd_mul_of_dvd_right (h.trans wb) _) (by omega)))
      omega
    have bound := component_short (by omega : 0 < y+2) (by omega : 0 < x+2)
      (same 2 (by decide)).symm.subset (by rw [r];exact dvd_mul_of_dvd_right wb _) db hb (by omega)
    rw [pow_succ,pow_two]
    exact Nat.mul_le_mul ((Nat.le_of_dvd (by positivity) da).trans (Nat.mul_le_mul (by omega) (by omega)))
      (bound.trans (by omega))
  have bound := component_short (by omega : 0 < y) (by omega : 0 < x)
    (same 0 (by decide)).symm.subset (by rw [l];exact dvd_mul_of_dvd_right ua _) da ha (by omega)
  have size := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) db
  rw [pow_succ',pow_two]
  exact Nat.mul_le_mul (bound.trans (by omega)) (size.trans (Nat.mul_le_mul (by omega) (by omega)))

end ErdosWoods.Three.Benelux.Shared
