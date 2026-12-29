import Three.BeneluxPowerResidue
import Three.BeneluxLiftSound

/-!
# Quotient powers in a dividing triple, with no size assumptions

The lower bound on x from the residue masks meets the threshold for
the cubic approximation theorem.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

theorem dividing_powers {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2)
    {i j a b n : ℕ} (ij : i<j) (hj : j<3) (hn : 1<n)
    (u : y+i=(x+i)*a^n) (v : y+j=(x+j)*b^n) :
    Nat.Coprime 6 n ∧ x^11 < 64*(y-x) := by
  have high := dividing_start hx lt same l m r
  refine ⟨?_,(Powers.common_gap (by omega) lt same ij hj hn u v).2 high⟩
  change Nat.Coprime (2*3) n
  apply Nat.Coprime.mul_left
  · apply Nat.prime_two.coprime_iff_not_dvd.mpr
    rintro ⟨k,rfl⟩
    apply Overlap.positions hx lt same ij hj
    refine ⟨(x+i)*a^k*((x+j)*b^k),?_⟩
    rw [u,v,mul_comm 2,pow_mul,pow_mul]
    ring
  apply Nat.prime_three.coprime_iff_not_dvd.mpr
  rintro ⟨k,rfl⟩
  rw [mul_comm 3,pow_mul] at u v
  exact Powers.no_two_cubes high lt ij hj u v

/-- Whenever two quotients are mth and nth powers, their exponents
have no common factor 2 or 3. At moderate gaps they are coprime. -/
theorem dividing_exponents {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x ∣ y) (c : x+1 ∣ y+1) (r : x+2 ∣ y+2)
    {i j a b m n : ℕ} (ij : i<j) (hj : j<3)
    (u : y+i=(x+i)*a^m) (v : y+j=(x+j)*b^n) :
    Nat.Coprime 6 (m.gcd n) ∧ (64*(y-x) ≤ x^11 → m.Coprime n) := by
  have mp : 0 < m := by
    by_contra! e
    rw [show m=0 by omega,pow_zero,mul_one] at u
    omega
  have pos := Nat.gcd_pos_of_pos_left n mp
  by_cases one : m.gcd n=1
  · exact ⟨by simp [one],fun _ => one⟩
  obtain ⟨t,ht⟩ := Nat.gcd_dvd_left m n
  obtain ⟨w,hw⟩ := Nat.gcd_dvd_right m n
  have e := dividing_powers hx lt same l c r ij hj (by omega : 1 < m.gcd n)
    (a:=a^t) (b:=b^w) (by rw [u,←pow_mul,mul_comm t,←ht])
    (by rw [v,←pow_mul,mul_comm w,←hw])
  exact ⟨e.1,fun h => (e.2.not_ge h).elim⟩

#print axioms dividing_powers
#print axioms dividing_exponents
end ErdosWoods.Three.Benelux.Shared
