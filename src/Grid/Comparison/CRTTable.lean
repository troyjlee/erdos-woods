module

public import Grid.Comparison.CRTCompute

/-! # Checking the packed table, including the gaps between entries -/

@[expose] public section
namespace ErdosWoods.Comparison.Four.CRT
set_option maxHeartbeats 0
set_option maxRecDepth 64000

def gap (a : Nat) : Nat → Bool
  | 0 => true
  | n+1 => !(prime (Nat.add a n)) && gap a n

def windows : Nat → Bool
  | 0 => true
  | i+1 =>
    let p := atIndex i
    let q := atIndex (Nat.add i 1)
    prime p && Nat.ble (Nat.add p 1) q && gap (Nat.add p 1) (Nat.sub q (Nat.add p 1)) &&
    windows i

theorem lower : atIndex 0 = 2 := by decide +kernel
theorem sentinel : atIndex count = bound + 1 := by decide +kernel
theorem table : windows count = true := by decide +kernel

end ErdosWoods.Comparison.Four.CRT
