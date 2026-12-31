import Three.BeneluxLocator

/-!
# Boundary rows for the normalized center

Given X=p³z, both shifts use the common expression u(u+1)(u²+1),
where u=X². Its shifted residue modulo p²⁶ must be N. For a nonzero
residue below 2²⁴ the test recovers V and checks both divisibilities.
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator

def boundaryRow (M δ u t : Nat) : Bool :=
  let N := Nat.mod (Nat.mul δ t) M
  bif Nat.ble 16777216 N then true else
    let V := Nat.div (Nat.sub (Nat.mul (Nat.add N δ) u) N) δ
    Nat.beq N 0 || !Nat.beq (Nat.mod (Nat.pow N 9) (Nat.pow V 2)) 0 ||
      Nat.beq (Nat.mod (Nat.pow N 4) V) 0

def boundaryBoth (p z : Nat) : Bool :=
  let u := Nat.pow (Nat.mul (Nat.pow p 3) z) 2
  let t := Nat.mul (Nat.mul u (Nat.succ u)) (Nat.succ (Nat.pow u 2))
  boundaryRow (Nat.pow p 26) 1 u t && boundaryRow (Nat.pow p 26) 2 u t

private theorem d0 : scan (boundaryBoth 2) 1 1 11 = true := by decide +kernel
private theorem d1 : scan (boundaryBoth 2) 1 65537 11 = true := by decide +kernel
private theorem d2 : scan (boundaryBoth 2) 1 131073 11 = true := by decide +kernel
private theorem d3 : scan (boundaryBoth 2) 1 196609 11 = true := by decide +kernel
private theorem d4 : scan (boundaryBoth 2) 1 262145 11 = true := by decide +kernel
private theorem d5 : scan (boundaryBoth 2) 1 327681 11 = true := by decide +kernel
private theorem d6 : scan (boundaryBoth 2) 1 393217 11 = true := by decide +kernel
private theorem d7 : scan (boundaryBoth 2) 1 458753 11 = true := by decide +kernel
private theorem t0 : scan (boundaryBoth 3) 1 1 11 = true := by decide +kernel
private theorem t1 : scan (boundaryBoth 3) 1 65537 11 = true := by decide +kernel
private theorem t2 : scan (boundaryBoth 3) 1 131073 11 = true := by decide +kernel
private theorem t3 : scan (boundaryBoth 3) 1 196609 11 = true := by decide +kernel

theorem boundary2 : scan (boundaryBoth 2) 1 1 14 = true :=
  join (join (join d0 d1) (join d2 d3)) (join (join d4 d5) (join d6 d7))
theorem boundary3 : scan (boundaryBoth 3) 1 1 13 = true :=
  join (join t0 t1) (join t2 t3)
theorem boundary5 : scan (boundaryBoth 5) 1 1 11 = true := by decide +kernel
theorem boundary7 : scan (boundaryBoth 7) 1 1 9 = true := by decide +kernel

end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator
