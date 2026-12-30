import Three.BeneluxMassBox

/-!
# Close coprime endpoint quotients

For y=xU and y+2=(x+2)W we have x(U−W)=2(W−1).
The matching supports put every prime dividing either quotient into the
gcd with x(x+2), whose odd part the auxiliary parameter controls.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Screen
open Shared

theorem endpoint_box {x y s U W : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (hU : y=x*U) (hW : y+2=(x+2)*W)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (lo : 2^19≤x) (hi : y+1<2^123) :
    0<W ∧ W<U ∧ 262144*(U-W)<W ∧ U<2^105 ∧ U.Coprime W := by
  obtain ⟨_,wp,cp,_⟩ := endpoint_support hx lt (same 0 (by decide)).symm.subset
    (same 2 (by decide)).symm.subset hU hW gap
  have uw : W<U := by
    by_contra! bad
    linarith only [Nat.mul_le_mul_left x bad,wp,hU,hW]
  have eq : x*(U-W)+2=2*W := by
    rw [Nat.mul_sub]
    have b := Nat.sub_add_cancel (Nat.mul_le_mul_left x uw.le)
    linarith only [b,hU,hW]
  have close : 262144*(U-W)<W := by
    linarith only [Nat.mul_le_mul_right (U-W) lo,eq]
  refine ⟨by omega,uw,close,?_,cp⟩
  by_contra! h
  linarith only [Nat.mul_le_mul lo h,hi,hU]

theorem endpoint_primes {x y U W n : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (hU : y=x*U) (hW : y+2=(x+2)*W)
    (dv : (U*W).gcd (x*(x+2)) ∣ 8*n)
    (d : ℕ) (prime : d.Prime) (h : d∣U*W) : d=2 ∨ d∣n := by
  have cover : d∣(U*W).gcd (x*(x+2)) := by
    apply Nat.dvd_gcd h
    rcases prime.dvd_mul.mp h with u|w
    · have v := prime.mem_primeFactors (show d∣y+0 by rw [hU,add_zero];exact dvd_mul_of_dvd_right u _) (by omega)
      exact dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors ((same 0 (by decide)).symm.subset v)) _
    have v := prime.mem_primeFactors (show d∣y+2 by rw [hW];exact dvd_mul_of_dvd_right w _) (by omega)
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors ((same 2 (by decide)).symm.subset v)) _
  rcases prime.dvd_mul.mp (cover.trans dv) with h|h
  · exact .inl ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp
      (prime.dvd_of_dvd_pow (show d∣2^3 from h)))
  exact .inr h

#print axioms endpoint_box
#print axioms endpoint_primes
end ErdosWoods.Three.Benelux.Dividing.Nine.Screen
