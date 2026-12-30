import Three.BeneluxSixthCheck

/-!
# Short lists for the twenty-third power below the cutoff

The gcd h divides A² and fixes u modulo h. When 2h ≥ A,
enumerate the possible divisors and then the offsets in that
residue class. For smaller h we need only the two integers
bracketing the square root of A¹² + 16 A¹¹.
-/

set_option autoImplicit false
set_option maxRecDepth 9500
set_option maxHeartbeats 650000000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Sixth
open Fifth

def shortList (A h : ℕ) : Bool :=
  let t := 14336*A
  decide (2*h<A) || block (fun i =>
    let u := t-i*h
    decide (u%4<2) || check u A)
    ((t-173400)/h) ((t-154000)/h+1-(t-173400)/h)

def mainTest (a : ℕ) : Bool :=
  Turn.fourth (shortList (129+8*a)) (129+8*a) 2

def direct (a z : ℕ) : Bool :=
  8*(a:ℤ)^12 % ((a:ℤ)^12+16*(a:ℤ)^11-(z:ℤ)^2) != 0

def bracket (a : ℕ) : Bool :=
  let A := 129+8*a
  let z := (A^12+16*A^11).sqrt
  direct A z && direct A (z+1)

theorem bracket_checked : block bracket 0 2032 = true := by decide +kernel

#print axioms bracket_checked
end ErdosWoods.Three.Benelux.Dividing.Nine.Sixth
