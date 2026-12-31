import Three.BeneluxLocator

/-!
# The lifts of the center congruence at defect two

When X = 4z, the congruence modulo 2¹⁷ leaves at most 128 choices
for N below 2²⁴. Each nonzero choice other than X² must fail
the test V ∣ 2N⁴. For odd z these checks use disjoint blocks of 512
centers. For even z, the stronger modulus 2²⁵ determines N uniquely.
-/

set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 4000

namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator

def rejectLift (u n : Nat) : Bool :=
  !Nat.beq (Nat.mod (Nat.mul 2 (Nat.pow n 4)) (Nat.sub (Nat.mul (Nat.succ n) u) n)) 0 ||
  Nat.beq n 0 || Nat.beq n u

def lifts (z : Nat) : Bool :=
  let u := Nat.pow (Nat.mul 4 z) 2
  let n := Nat.mod (Nat.mul (Nat.mul u (Nat.succ u)) (Nat.succ (Nat.pow u 2))) 131072
  scan (rejectLift u) 131072 n 2

private theorem page0 : scan lifts 2 251 4 = true := by decide +kernel
private theorem page1 : scan lifts 2 1275 4 = true := by decide +kernel
private theorem page2 : scan lifts 2 2299 4 = true := by decide +kernel
private theorem page3 : scan lifts 2 3323 4 = true := by decide +kernel
private theorem page4 : scan lifts 2 4347 4 = true := by decide +kernel
private theorem page5 : scan lifts 2 5371 4 = true := by decide +kernel
private theorem page6 : scan lifts 2 6395 4 = true := by decide +kernel
private theorem page7 : scan lifts 2 7419 4 = true := by decide +kernel
private theorem page8 : scan lifts 2 8443 4 = true := by decide +kernel
private theorem page9 : scan lifts 2 9467 4 = true := by decide +kernel
private theorem page10 : scan lifts 2 10491 4 = true := by decide +kernel
private theorem page11 : scan lifts 2 11515 4 = true := by decide +kernel
private theorem page12 : scan lifts 2 12539 4 = true := by decide +kernel
private theorem page13 : scan lifts 2 13563 4 = true := by decide +kernel
private theorem page14 : scan lifts 2 14587 4 = true := by decide +kernel
private theorem page15 : scan lifts 2 15611 4 = true := by decide +kernel
private theorem page16 : scan lifts 2 16635 4 = true := by decide +kernel
private theorem page17 : scan lifts 2 17659 4 = true := by decide +kernel
private theorem page18 : scan lifts 2 18683 4 = true := by decide +kernel
private theorem page19 : scan lifts 2 19707 4 = true := by decide +kernel
private theorem page20 : scan lifts 2 20731 4 = true := by decide +kernel
private theorem page21 : scan lifts 2 21755 4 = true := by decide +kernel
private theorem page22 : scan lifts 2 22779 4 = true := by decide +kernel
private theorem page23 : scan lifts 2 23803 4 = true := by decide +kernel
private theorem page24 : scan lifts 2 24827 4 = true := by decide +kernel
private theorem page25 : scan lifts 2 25851 4 = true := by decide +kernel
private theorem page26 : scan lifts 2 26875 4 = true := by decide +kernel
private theorem page27 : scan lifts 2 27899 4 = true := by decide +kernel
private theorem page28 : scan lifts 2 28923 4 = true := by decide +kernel
private theorem page29 : scan lifts 2 29947 4 = true := by decide +kernel
private theorem page30 : scan lifts 2 30971 4 = true := by decide +kernel
private theorem page31 : scan lifts 2 31995 4 = true := by decide +kernel

theorem lifts_pass : scan lifts 2 251 9 = true :=
  (join
    (join
      (join
        (join (join page0 page1) (join page2 page3))
        (join (join page4 page5) (join page6 page7)))
      (join
        (join (join page8 page9) (join page10 page11))
        (join (join page12 page13) (join page14 page15))))
    (join
      (join
        (join (join page16 page17) (join page18 page19))
        (join (join page20 page21) (join page22 page23)))
      (join
        (join (join page24 page25) (join page26 page27))
        (join (join page28 page29) (join page30 page31)))))

theorem eighth_pass : scan (clear 8 33554432 2 1 16777216) 1 126 9 = true := by decide +kernel

end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator
