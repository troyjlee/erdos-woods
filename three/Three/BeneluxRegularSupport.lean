import Three.BeneluxRegularCoprime

/-! # The common divisor controls all primes occurring at the endpoints -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Regular

theorem support {x y R S V U W s : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (left : y=x*U) (right : y+2=(x+2)*W)
    (ex : x+1=R*S) (ey : y+1=(x+1)*V) (vr : V=R^8)
    (gap : y-x=x*(x+1)*(x+2)*s) :
    ∃ t : ℤ, (R:ℤ)^4-S^4=t*((x:ℤ)*((x:ℤ)+2)) ∧
      (U*W).primeFactors.prod id ∣ (U*W).gcd (x*(x+2)) ∧
      (U*W).gcd (x*(x+2)) ∣ (4*t^2-25).natAbs := by
  obtain ⟨t,h,d⟩ := triple hx left right ex (by rwa [←vr]) gap lt
  refine ⟨t,h,Nat.dvd_gcd (Nat.prod_primeFactors_dvd _) ?_,d⟩
  have p : U*W ∣ y*(y+2) := by
    rw [right,left]
    exact Nat.mul_dvd_mul (dvd_mul_left _ _) (dvd_mul_left _ _)
  apply (Nat.prod_primeFactors_dvd_iff (by positivity:x*(x+2)≠0)).mpr
  have a : x.primeFactors=y.primeFactors := same 0 (by decide)
  have b : (x+2).primeFactors=(y+2).primeFactors := same 2 (by decide)
  have c := Nat.primeFactors_mono p (mul_ne_zero (by omega : y≠0) (by omega : y+2≠0))
  rw [Nat.primeFactors_mul (by omega : x≠0) (by omega : x+2≠0),a,b]
  rwa [Nat.primeFactors_mul (by omega : y≠0) (by omega : y+2≠0)] at c

#print axioms support
end ErdosWoods.Three.Benelux.Regular
