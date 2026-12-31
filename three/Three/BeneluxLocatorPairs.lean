import Three.BeneluxLocator

/-!
# Center search at the half-step cap

The proved cubic estimate is X³ < 48D² 2⁵³. For each D the exponent
below is chosen so that D² 2^(k+5) covers the full interval. Both
normalizations of the original gap are tested.
-/

set_option autoImplicit false
set_option maxHeartbeats 14000000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator

def depth (D : Nat) : Nat :=
  bif Nat.ble D 3 then 13 else bif Nat.ble D 6 then 12 else
  bif Nat.ble D 10 then 11 else bif Nat.ble D 17 then 10 else 9

def rangeTest (D : Nat) : Bool :=
  Nat.ble (48*D^2*2^53) ((D^2*2^(depth D+5))^3) &&
    Nat.ble 100000000 (D^17)

def centers (D δ : Nat) : Bool :=
  scan (clear (D^2) (D^17) D δ 100000000) 1 (1000/(D^2)+1) (depth D)

def both (D : Nat) := rangeTest D && centers D 1 && centers D 2

theorem pair3 : both 3 = true := by decide +kernel
theorem pair4 : both 4 = true := by decide +kernel
theorem pair5 : both 5 = true := by decide +kernel
theorem pair6 : both 6 = true := by decide +kernel
theorem pair7 : both 7 = true := by decide +kernel
theorem pair8 : both 8 = true := by decide +kernel
theorem pair9 : both 9 = true := by decide +kernel
theorem pair10 : both 10 = true := by decide +kernel
theorem pair11 : both 11 = true := by decide +kernel
theorem pair12 : both 12 = true := by decide +kernel
theorem pair13 : both 13 = true := by decide +kernel
theorem pair14 : both 14 = true := by decide +kernel
theorem pair15 : both 15 = true := by decide +kernel
theorem pair16 : both 16 = true := by decide +kernel
theorem pair17 : both 17 = true := by decide +kernel
theorem pair18 : both 18 = true := by decide +kernel
theorem pair19 : both 19 = true := by decide +kernel
theorem pair20 : both 20 = true := by decide +kernel
theorem pair21 : both 21 = true := by decide +kernel
theorem pair22 : both 22 = true := by decide +kernel
theorem pair23 : both 23 = true := by decide +kernel
theorem pair24 : both 24 = true := by decide +kernel
theorem pair25 : both 25 = true := by decide +kernel
theorem pair26 : both 26 = true := by decide +kernel
theorem pair27 : both 27 = true := by decide +kernel
theorem pair28 : both 28 = true := by decide +kernel
theorem pair29 : both 29 = true := by decide +kernel
theorem pair30 : both 30 = true := by decide +kernel

theorem checked {D : Nat} (l : 3≤D) (u : D≤30) : both D = true := by
  have cases : D=3 ∨ D=4 ∨ D=5 ∨ D=6 ∨ D=7 ∨ D=8 ∨ D=9 ∨ D=10 ∨ D=11 ∨ D=12 ∨ D=13 ∨ D=14 ∨ D=15 ∨ D=16 ∨ D=17 ∨ D=18 ∨ D=19 ∨ D=20 ∨ D=21 ∨ D=22 ∨ D=23 ∨ D=24 ∨ D=25 ∨ D=26 ∨ D=27 ∨ D=28 ∨ D=29 ∨ D=30 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pair3
  · exact pair4
  · exact pair5
  · exact pair6
  · exact pair7
  · exact pair8
  · exact pair9
  · exact pair10
  · exact pair11
  · exact pair12
  · exact pair13
  · exact pair14
  · exact pair15
  · exact pair16
  · exact pair17
  · exact pair18
  · exact pair19
  · exact pair20
  · exact pair21
  · exact pair22
  · exact pair23
  · exact pair24
  · exact pair25
  · exact pair26
  · exact pair27
  · exact pair28
  · exact pair29
  · exact pair30

end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator
