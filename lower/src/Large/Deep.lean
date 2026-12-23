module

public import Grid.Comparison.ScreenCompute

/-!
# Lower bounds for neighbouring radicals below 2^57

Remove the full powers of the small primes, retaining one copy of each
in d. For q above the square of the cutoff, use the cutoff whenever
the residue tests fail to exclude a square.
-/

@[expose] public section
namespace ErdosWoods.Comparison.ThreeRange

def notSquare (q : Nat) : Bool :=
  Four.Screen.nonSquare q ||
  Four.Screen.miss q 37 96068509339 ||
  Four.Screen.miss q 41 1870503675703 ||
  Four.Screen.miss q 43 3678700564051 ||
  Four.Screen.miss q 47 4626135339999 ||
  Four.Screen.miss q 53 5310023542746835 ||
  Four.Screen.miss q 59 156326468341437115 ||
  Four.Screen.miss q 61 1662926210933060155 ||
  Four.Screen.miss q 67 61808106872519771731 ||
  Four.Screen.miss q 71 20052041432995567487 ||
  Four.Screen.miss q 73 9059857384996697084767 ||
  Four.Screen.miss q 79 89932533647391829339959 ||
  Four.Screen.miss q 83 2911111237809585785085595

def deep (w n : Nat) : Nat :=
  let d := Nat.gcd n w
  let q := n / Nat.gcd n (d^57)
  d * (bif Nat.ble q (524288^2) || notSquare q then q else 524288)

def largeNear (w s n : Nat) : Nat :=
  let a := deep w n
  bif Nat.ble s a then a else s

end ErdosWoods.Comparison.ThreeRange
