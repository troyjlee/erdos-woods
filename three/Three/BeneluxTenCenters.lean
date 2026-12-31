import Three.BeneluxLocator

/-!
# Rows for the strict tenth-power test

For p = 2 we index by X/16 and recover N modulo 2³⁵. For p = 3,5
we index by N/p⁸ and recover V/p³⁵ instead. Both tests require that
V² divides N⁹ and V does not divide N⁴.
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator

def tenClear (N V : Nat) : Bool :=
  !Nat.beq (Nat.mod (Nat.pow N 9) (Nat.pow V 2)) 0 ||
    Nat.beq (Nat.mod (Nat.pow N 4) V) 0

def tenDyad (z : Nat) : Bool :=
  let u := Nat.pow (Nat.mul 16 z) 2
  let N := Nat.mod (Nat.mul (Nat.mul u (Nat.succ u)) (Nat.succ (Nat.pow u 2))) 34359738368
  bif Nat.ble 134217728 N then true else
    Nat.beq N 0 || tenClear N (Nat.sub (Nat.mul (Nat.succ N) u) N)

def tenOdd (p δ n : Nat) : Bool :=
  let N := Nat.mul (Nat.pow p 8) n
  let h := Nat.add N δ
  let w := bif Nat.beq δ 1 then 1 else Nat.div (Nat.succ h) 2
  let C := Nat.sub h (Nat.mod (Nat.mul (Nat.pow p 5) (Nat.pow (Nat.mul n w) 5)) h)
  tenClear N (Nat.mul (Nat.pow p 35) C)

private theorem d0 : scan tenDyad 1 1 11 = true := by decide +kernel
private theorem d1 : scan tenDyad 1 65537 11 = true := by decide +kernel
private theorem d2 : scan tenDyad 1 131073 11 = true := by decide +kernel
private theorem d3 : scan tenDyad 1 196609 11 = true := by decide +kernel
private theorem d4 : scan tenDyad 1 262145 11 = true := by decide +kernel
private theorem d5 : scan tenDyad 1 327681 11 = true := by decide +kernel
private theorem d6 : scan tenDyad 1 393217 11 = true := by decide +kernel
private theorem d7 : scan tenDyad 1 458753 11 = true := by decide +kernel
private theorem d8 : scan tenDyad 1 524289 11 = true := by decide +kernel
private theorem d9 : scan tenDyad 1 589825 11 = true := by decide +kernel
private theorem d10 : scan tenDyad 1 655361 11 = true := by decide +kernel
private theorem d11 : scan tenDyad 1 720897 11 = true := by decide +kernel
private theorem d12 : scan tenDyad 1 786433 11 = true := by decide +kernel
private theorem d13 : scan tenDyad 1 851969 11 = true := by decide +kernel
private theorem d14 : scan tenDyad 1 917505 11 = true := by decide +kernel
private theorem d15 : scan tenDyad 1 983041 11 = true := by decide +kernel

theorem ten_two : scan tenDyad 1 1 15 = true :=
  join
    (join (join (join d0 d1) (join d2 d3)) (join (join d4 d5) (join d6 d7)))
    (join (join (join d8 d9) (join d10 d11)) (join (join d12 d13) (join d14 d15)))

theorem ten_three_one : scan (tenOdd 3 1) 1 1 10 = true := by decide +kernel
theorem ten_three_two : scan (tenOdd 3 2) 1 1 10 = true := by decide +kernel
theorem ten_five_one : scan (tenOdd 5 1) 1 1 4 = true := by decide +kernel
theorem ten_five_two : scan (tenOdd 5 2) 1 1 4 = true := by decide +kernel

end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator
