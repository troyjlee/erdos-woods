import Three.BeneluxTraceCenter
import Three.BeneluxEvenNinth
import Three.BeneluxSignFour

/-! # Ten primes for an even ninth-power center away from multiples of sixty -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared
open Dividing.Nine

theorem even_center_ten {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) (even : 2∣x+1) (cap : y+1∣(x+1)^9)
    (miss : ¬60∣x+1) :
    6 ≤ (x+1).primeFactors.card ∧ 10 ≤ (x*(x+1)*(x+2)).primeFactors.card := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pr,_⟩ :=
    even_center_orbit hx lt same l m r even cap miss
  have mid6 : 6 ≤ (x+1).primeFactors.card := by
    have h := pr.2.1
    split_ifs at h <;> omega
  refine ⟨mid6,?_⟩
  have ends := dividing_four hx lt same l r
  have cp : (x*(x+2)).Coprime (x+1) :=
    Nat.Coprime.mul_left (by simp) (show (x+1).Coprime (x+1+1) by simp).symm
  rw [mul_right_comm,Nat.primeFactors_mul (by positivity) (by omega),
    Finset.card_union_of_disjoint cp.disjoint_primeFactors]
  omega

#print axioms even_center_ten
end ErdosWoods.Three.Benelux.Shared
