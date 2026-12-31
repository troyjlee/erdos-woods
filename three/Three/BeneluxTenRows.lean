import Three.BeneluxFifthRow

/-!
# Testing a strict upper bound of ten on the center ratios

Let b=gcd(D,X/D) and Z=bD. Then b divides D and D divides b¹⁴.
The test runs through D=b(r+1) with Z within the height bound.
Write u=a+δ³D and m=aZ². For y=δA, cancellation modulo m gives
y ≡ u³ (mod m) and y m ≤ δu⁴. These bound the first search.
The second search uses the usual residue for A when A<a.
-/

set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 20000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator.Ten

def reject (δ u m y : Nat) : Bool :=
  let f := Nat.mul δ (Nat.pow u 4)
  let R := Nat.div f y
  let c := Nat.mul δ u
  Nat.beq y 0 || !Nat.beq (Nat.mod y δ) 0 || !Nat.beq (Nat.mod f y) 0 ||
    Nat.ble R c || !Nat.beq (Nat.mod (Nat.sub R c) m) 0

def small (D b δ a : Nat) : Bool :=
  let u := Nat.add a (Nat.mul (Nat.pow δ 3) D)
  let m := Nat.mul a (Nat.pow (Nat.mul b D) 2)
  let y := Nat.mod (Nat.pow u 3) m
  let k := Nat.div (Nat.mul δ (Nat.pow u 4)) (Nat.pow m 2)
  !Nat.beq (Nat.gcd a (Nat.mul (Nat.pow δ 4) D)) 1 ||
    below (fun i => reject δ u m (Nat.add y (Nat.mul m i))) (Nat.succ k)

def first (D b δ : Nat) : Bool :=
  let n := Nat.div (Nat.mul 4 (Nat.mul (Nat.pow δ 3) D)) 32
  below (fun i => scan (small D b δ) 1 (Nat.succ (Nat.mul 32 i)) 0) (Nat.succ n)

def tiny (D b δ a : Nat) : Bool :=
  let u := Nat.add a (Nat.mul (Nat.pow δ 3) D)
  let m := Nat.mul a (Nat.pow (Nat.mul b D) 2)
  !Nat.beq (Nat.gcd a (Nat.mul (Nat.pow δ 4) D)) 1 ||
    reject δ u m (Nat.mul δ (residue D δ a))

def second (D b δ : Nat) : Bool := scan (tiny D b δ) 1 1 10

def skip (D : Nat) :=
  below (fun i => !Nat.beq (Nat.mod D (Nat.pow (Nat.add i 2) 3)) 0) 11

def both (f : Nat → Nat → Nat → Bool) (D b : Nat) : Bool :=
  !Nat.beq (Nat.mod (Nat.pow b 14) D) 0 || skip D ||
    (f D b 1 && (Nat.beq (Nat.mod D 2) 0 || f D b 2))

def test (f : Nat → Nat → Nat → Bool) (L b : Nat) : Bool :=
  below (fun i => both f (Nat.mul b (Nat.succ i)) b) (Nat.div L (Nat.pow b 2))

def page (f : Nat → Nat → Nat → Bool) (L w i : Nat) : Bool :=
  below (fun j => test f L (Nat.add 2 (Nat.add (Nat.mul w i) j))) w

theorem f0 : page first 23171 5 0 = true := by decide +kernel
theorem f1 : page first 23171 5 1 = true := by decide +kernel
theorem f2 : page first 23171 5 2 = true := by decide +kernel
theorem f3 : page first 23171 5 3 = true := by decide +kernel
theorem f4 : page first 23171 5 4 = true := by decide +kernel
theorem f5 : page first 23171 5 5 = true := by decide +kernel
theorem f6 : page first 23171 5 6 = true := by decide +kernel
theorem f7 : page first 23171 5 7 = true := by decide +kernel
theorem f8 : page first 23171 5 8 = true := by decide +kernel
theorem f9 : page first 23171 5 9 = true := by decide +kernel
theorem f10 : page first 23171 5 10 = true := by decide +kernel
theorem f11 : page first 23171 5 11 = true := by decide +kernel
theorem f12 : page first 23171 5 12 = true := by decide +kernel
theorem f13 : page first 23171 5 13 = true := by decide +kernel
theorem f14 : page first 23171 5 14 = true := by decide +kernel
theorem f15 : page first 23171 5 15 = true := by decide +kernel
theorem f16 : page first 23171 5 16 = true := by decide +kernel
theorem f17 : page first 23171 5 17 = true := by decide +kernel
theorem f18 : page first 23171 5 18 = true := by decide +kernel
theorem f19 : page first 23171 5 19 = true := by decide +kernel
theorem f20 : page first 23171 5 20 = true := by decide +kernel
theorem f21 : page first 23171 5 21 = true := by decide +kernel
theorem f22 : page first 23171 5 22 = true := by decide +kernel
theorem f23 : page first 23171 5 23 = true := by decide +kernel
theorem f24 : page first 23171 5 24 = true := by decide +kernel
theorem f25 : page first 23171 5 25 = true := by decide +kernel
theorem f26 : page first 23171 5 26 = true := by decide +kernel
theorem f27 : page first 23171 5 27 = true := by decide +kernel
theorem f28 : page first 23171 5 28 = true := by decide +kernel
theorem f29 : page first 23171 5 29 = true := by decide +kernel
theorem f30 : page first 23171 5 30 = true := by decide +kernel
theorem f31 : page first 23171 5 31 = true := by decide +kernel

theorem s0 : page second 2500 2 0 = true := by decide +kernel
theorem s1 : page second 2500 2 1 = true := by decide +kernel
theorem s2 : page second 2500 2 2 = true := by decide +kernel
theorem s3 : page second 2500 2 3 = true := by decide +kernel
theorem s4 : page second 2500 2 4 = true := by decide +kernel
theorem s5 : page second 2500 2 5 = true := by decide +kernel
theorem s6 : page second 2500 2 6 = true := by decide +kernel
theorem s7 : page second 2500 2 7 = true := by decide +kernel
theorem s8 : page second 2500 2 8 = true := by decide +kernel
theorem s9 : page second 2500 2 9 = true := by decide +kernel
theorem s10 : page second 2500 2 10 = true := by decide +kernel
theorem s11 : page second 2500 2 11 = true := by decide +kernel
theorem s12 : page second 2500 2 12 = true := by decide +kernel
theorem s13 : page second 2500 2 13 = true := by decide +kernel
theorem s14 : page second 2500 2 14 = true := by decide +kernel
theorem s15 : page second 2500 2 15 = true := by decide +kernel
theorem s16 : page second 2500 2 16 = true := by decide +kernel
theorem s17 : page second 2500 2 17 = true := by decide +kernel
theorem s18 : page second 2500 2 18 = true := by decide +kernel
theorem s19 : page second 2500 2 19 = true := by decide +kernel
theorem s20 : page second 2500 2 20 = true := by decide +kernel
theorem s21 : page second 2500 2 21 = true := by decide +kernel
theorem s22 : page second 2500 2 22 = true := by decide +kernel
theorem s23 : page second 2500 2 23 = true := by decide +kernel
theorem s24 : page second 2500 2 24 = true := by decide +kernel

end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator.Ten
