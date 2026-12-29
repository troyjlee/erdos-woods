import Three.BeneluxScore

/-!
# Two distinct primes in the endpoint multiplier

Write U=y/x and W=(y+2)/(x+2). Each prime of either quotient
divides s+1, including the prime two. Since U-W=(x+1)s, the
quotients are coprime. No parity hypothesis on x or s is needed.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

private theorem endpoint_factor {p u x t s : ℕ} (hp : p.Prime) (hu : p ∣ u) (hx : p ∣ x)
    (id : 2*u = 2*(s+1) + x*t*s) : p ∣ s+1 := by
  by_cases two : p = 2
  · subst p
    by_contra missing
    have ds : 2 ∣ s := by omega
    have m : 4 ∣ x*t*s := Nat.mul_dvd_mul (dvd_mul_of_dvd_left hx t) ds
    have n : 4 ∣ 2*u := Nat.mul_dvd_mul_left 2 hu
    omega
  have m : p ∣ x*t*s := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hx t) _
  have n : p ∣ 2*u := dvd_mul_of_dvd_right hu _
  rw [id,←Nat.dvd_add_iff_left m] at n
  exact (hp.dvd_mul.mp n).resolve_left (fun h =>
    two ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one))

/-- Only the inclusions of the two endpoint supports are needed. -/
theorem endpoint_support {x y s U W : ℕ} (hx : 0 < x) (lt : x < y)
    (left : y.primeFactors ⊆ x.primeFactors)
    (right : (y+2).primeFactors ⊆ (x+2).primeFactors)
    (l : y = x*U) (r : y+2 = (x+2)*W)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*s) :
    1 < U ∧ 1 < W ∧ U.Coprime W ∧
    ∀ p : ℕ, p.Prime → p ∣ U*W → p ∣ s+1 ∧ ¬p ∣ x+1 := by
  have up : 1 < U := Nat.lt_of_mul_lt_mul_left (a:=x) (by rw [mul_one,←l]; exact lt)
  have wp : 1 < W := Nat.lt_of_mul_lt_mul_left (a:=x+2)
    (by rw [mul_one,←r]; omega)
  have e : 2*y = 2*x + x*(x+1)*(x+2)*s := by omega
  have f : 2*U = 2*(s+1) + x*(x+3)*s := by
    apply Nat.eq_of_mul_eq_mul_left hx
    linarith only [e,l]
  have g : 2*W = 2*(s+1) + (x+2)*(x-1)*s := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x+2)
    have h := congrArg (fun a => (x+2)^2*a*s) (Nat.sub_add_cancel hx)
    linarith only [e,r,h]
  have difference : U = W + (x+1)*s := by
    have h := congrArg (fun a => (x+2)*a*s) (Nat.sub_add_cancel hx)
    linarith only [f,g,h]
  have support (p : ℕ) (hp : p.Prime) (dv : p ∣ U*W) :
      p ∣ s+1 ∧ ¬p ∣ x+1 := by
    rcases hp.dvd_mul.mp dv with a|b
    · have dy : p ∣ y := by rw [l]; exact dvd_mul_of_dvd_right a _
      have dx := Nat.dvd_of_mem_primeFactors (left (hp.mem_primeFactors dy (by omega)))
      exact ⟨endpoint_factor hp a dx f,fun dm =>
        hp.ne_one (Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right dx).mpr dm))⟩
    · have dy : p ∣ y+2 := by rw [r]; exact dvd_mul_of_dvd_right b _
      have dx := Nat.dvd_of_mem_primeFactors (right (hp.mem_primeFactors dy (by omega)))
      exact ⟨endpoint_factor hp b dx g,fun dm =>
        hp.ne_one (Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right dm).mpr dx))⟩
  refine ⟨up,wp,?_,support⟩
  apply Nat.coprime_of_dvd
  intro p hp hu hw
  obtain ⟨a,b⟩ := support p hp (dvd_mul_of_dvd_left hu W)
  rw [difference,←Nat.dvd_add_iff_right hw] at hu
  have ds := (hp.dvd_mul.mp hu).resolve_left b
  exact hp.ne_one (Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right ds).mpr a))

theorem endpoint_primes {x y s : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (r : x+2 ∣ y+2)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*s) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u ≠ v ∧ u ∣ s+1 ∧ v ∣ s+1 ∧
      ¬u ∣ x+1 ∧ ¬v ∣ x+1 := by
  obtain ⟨U,l⟩ := l
  obtain ⟨W,r⟩ := r
  obtain ⟨up,wp,cp,support⟩ := endpoint_support (by omega) lt
    (same 0 (by decide)).symm.subset (same 2 (by decide)).symm.subset l r eq
  obtain ⟨u,pu,du⟩ := Nat.exists_prime_and_dvd (show U ≠ 1 by omega)
  obtain ⟨v,pv,dv⟩ := Nat.exists_prime_and_dvd (show W ≠ 1 by omega)
  obtain ⟨su,xu⟩ := support u pu (dvd_mul_of_dvd_left du W)
  obtain ⟨sv,xv⟩ := support v pv (dvd_mul_of_dvd_right dv U)
  refine ⟨u,v,pu,pv,?_,su,sv,xu,xv⟩
  rintro rfl
  have h := Nat.dvd_gcd du dv
  rw [cp.gcd_eq_one] at h
  exact pu.ne_one (Nat.eq_one_of_dvd_one h)

#print axioms endpoint_support
#print axioms endpoint_primes
end ErdosWoods.Three.Benelux.Shared
