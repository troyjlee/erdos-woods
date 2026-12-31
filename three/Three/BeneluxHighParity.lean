import Three.BeneluxHighQuotient
import Three.BeneluxTripleParity

/-!
# Parity of the selected part of the middle term

If the selected part is even then the larger middle term is divisible
by eight. The matching starts must then both be seven modulo eight.
The selected part retains the entire power of two in the smaller center.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux

theorem highPart_parity {x y : ℕ} (hx : 0<x) (hy : 0<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : x+1∣y+1) (large : 1<highPart (x+1) (y+1)) :
    3≤highPart (x+1) (y+1) ∧ (2∣highPart (x+1) (y+1) → 8∣highPart (x+1) (y+1)) := by
  let P := highPart (x+1) (y+1)
  have even : 2∣P → 8∣P := by
    intro de
    have pow : 8∣P^9 := (show 8∣(2:ℕ)^9 by decide).trans (pow_dvd_pow_of_dvd de _)
    have dy : 8∣y+1 := (dvd_mul_of_dvd_right pow (x+1)).trans
      (highPart_ninth (by omega) (by omega) div)
    have dx : 8∣x+1 := by
      have := triple_mod_eight hx hy same
      omega
    have cop : Nat.Coprime 2 ((x+1)/P) :=
      (highPart_coprime (by omega : 0<x+1) (y+1)).of_dvd_left de
    apply (cop.pow_left 3).dvd_of_dvd_mul_right
    rwa [show P*((x+1)/P)=x+1 from Nat.mul_div_cancel' (highPart_dvd _ _)]
  exact ⟨by change 3≤P;change 1<P at large;omega,even⟩

#print axioms highPart_parity

end ErdosWoods.Three.Benelux
