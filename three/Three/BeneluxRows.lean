import Three.BeneluxWheel
import Three.BeneluxSearch
import Three.BeneluxDependent

/-!
# A kernel-checked initial range for the Benelux inequality

Generate the two smaller-support entries as multiples of their common
odd radical r, with extra factors among 2 and the primes of r.
For a possible violation the gap is at least 2 r² (r+2).
The wheel gives a lower bound on the radical of each neighbour. Only
when this leaves a candidate do we enumerate the smaller entry and
test whether its neighbour has the required divisibility. We test both
placements of the smaller odd radical. Reaching zero fuel fails the test.

The recursion and its coverage proof follow lower/src/Large/Rows.lean.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux
namespace Initial

def visit (test : ℕ → Bool) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => false
  | fuel+1, m, ps => Nat.ble (cap+1) m ||
    match ps with
    | [] => test m
    | p::qs => visit test fuel m qs && visit test fuel (m*p) (p::qs)

def primes (r : ℕ) : List ℕ :=
  2 :: (List.range (r+1)).filter fun p =>
    Nat.ble 3 p && Nat.beq (r%p) 0 && decide p.Prime

def check (r : ℕ) (test : ℕ → Bool) : Bool := visit test 48 r (primes r)

def mismatch (x y : ℕ) : Bool :=
  !(Nat.beq (x^30 % y) 0 && Nat.beq (y^30 % x) 0)

def row (r : ℕ) : Bool :=
  Nat.ble r 1 || Nat.beq (r%2) 0 ||
    check r (fun n => Nat.ble n (2*r*(r+2)*r) ||
      (Nat.ble n (r*(r+2)*price (n+1)) && Nat.ble n (r*(r+2)*price (n-1))) ||
      check r (fun c => Nat.ble (n+1) (c + 2*r*(r+2)*r) ||
        (mismatch (c+1) (n+1) && mismatch (c-1) (n-1))))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem checked : (List.range 794).all row = true := by decide +kernel

end Initial
end ErdosWoods.Three.Benelux
