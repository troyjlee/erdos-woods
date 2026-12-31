import Three.BeneluxLocatorQuotient

/-!
# Complementary quotient tests for the cap 48/5

Here D³ divides N. Test (a+δ³D)⁴ = A(δ(a+δ³D)+Na)
by subtracting the constant term and reducing modulo AaD³.
Only multiples of 8 and 27 occur in the two small prime cases.
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator.Fifth

def rejectA (D δ a A : Nat) : Bool :=
  let u := Nat.add a (Nat.mul (Nat.pow δ 3) D)
  let b := Nat.mul (Nat.mul δ u) A
  let f := Nat.pow u 4
  Nat.beq A 0 || Nat.ble f b || !Nat.beq (Nat.gcd a (Nat.mul (Nat.pow δ 4) D)) 1 ||
    !Nat.beq (Nat.mod (Nat.sub f b) (Nat.mul (Nat.mul a A) (Nat.pow D 3))) 0

def smallRow (D δ a : Nat) : Bool :=
  let u := Nat.add a (Nat.mul (Nat.pow δ 3) D)
  let k := Nat.div (Nat.pow u 4) (Nat.mul (Nat.mul 2 (Nat.pow D 4)) (Nat.pow a 2))
  below (fun i => rejectA D δ a (Nat.add (residue D δ a) (Nat.mul i a))) (Nat.succ k)

def narrow (D δ : Nat) : Bool :=
  below (fun i => smallRow D δ (Nat.succ i)) (Nat.mul (Nat.mul 4 (Nat.pow δ 3)) D)

def first (D : Nat) := narrow D 1 && narrow D 2

theorem firstEight : below (fun i => first (8*i)) 32 = true := by decide +kernel
theorem firstCube : below (fun i => first (27*i)) 10 = true := by decide +kernel

def little (D a : Nat) := rejectA D 1 a (residue D 1 a)

theorem secondEight :
    below (fun i => scan (little (8*(i+1))) 1 1 9) 8 = true := by decide +kernel

end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator.Fifth
