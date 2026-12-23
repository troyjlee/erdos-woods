module

public import Large.Data

/-!
# Computing the wheel through 2^19

Each leaf covers eight integers. Only the four odd candidates require
a gcd test, since the tiny wheel already includes two.
-/

@[expose] public section
namespace ErdosWoods.Comparison.ThreeRange.WheelProduct

def atom (n : Nat) : Nat :=
  bif Nat.beq (Nat.gcd n tinyWheel) 1 then n else 1

def tree (i : Nat) : Nat → Nat
  | 0 =>
    Nat.mul (Nat.mul (atom (Nat.add i 1)) (atom (Nat.add i 3)))
      (Nat.mul (atom (Nat.add i 5)) (atom (Nat.add i 7)))
  | k+1 => Nat.mul (tree i k) (tree (Nat.add i (Nat.shiftLeft 8 k)) k)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem product : bigWheel = Nat.mul tinyWheel (tree 0 16) := by decide +kernel

#print axioms product

end ErdosWoods.Comparison.ThreeRange.WheelProduct
