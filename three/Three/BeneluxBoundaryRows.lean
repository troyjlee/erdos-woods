import Three.BeneluxFifthRow

/-! # Quotient searches when a square divides D and D⁴ < h -/

set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 12000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator.Boundary
open Fifth

def skip (D : Nat) : Bool :=
  below (fun i => !Nat.beq (Nat.mod D (Nat.pow (Nat.add i 2) 2)) 0) 21

def row (D δ a : Nat) : Bool :=
  let u := Nat.add a (Nat.mul (Nat.pow δ 3) D)
  let k := Nat.div (Nat.pow u 4) (Nat.mul (Nat.pow D 4) (Nat.pow a 2))
  below (fun i => rejectA D δ a (Nat.add (residue D δ a) (Nat.mul i a))) (Nat.succ k)

def first (D : Nat) : Bool := skip D ||
  (below (fun j => row D 1 (Nat.succ j)) (Nat.mul 4 D) &&
    (Nat.beq (Nat.mod D 2) 0 ||
     below (fun j => scan (row D 2) 1 (Nat.succ (Nat.mul 32 j)) 0) D))

def single (D δ a : Nat) := rejectA D δ a (residue D δ a)

def second (D : Nat) : Bool := skip D ||
  (scan (single D 1) 1 1 10 &&
   (Nat.beq (Nat.mod D 2) 0 || scan (single D 2) 1 1 10))

def block (f : Nat → Bool) (width j : Nat) : Bool :=
  below (fun i => f (Nat.add (Nat.mul width j) i)) width

theorem f0 : block first 32 0 = true := by decide +kernel
theorem f1 : block first 32 1 = true := by decide +kernel
theorem f2 : block first 32 2 = true := by decide +kernel
theorem f3 : block first 32 3 = true := by decide +kernel
theorem f4 : block first 32 4 = true := by decide +kernel
theorem f5 : block first 32 5 = true := by decide +kernel
theorem f6 : block first 32 6 = true := by decide +kernel
theorem f7 : block first 32 7 = true := by decide +kernel
theorem f8 : block first 32 8 = true := by decide +kernel
theorem f9 : block first 32 9 = true := by decide +kernel
theorem f10 : block first 32 10 = true := by decide +kernel
theorem f11 : block first 32 11 = true := by decide +kernel
theorem f12 : block first 32 12 = true := by decide +kernel
theorem f13 : block first 32 13 = true := by decide +kernel
theorem f14 : block first 32 14 = true := by decide +kernel
theorem f15 : block first 32 15 = true := by decide +kernel

theorem s0 : block second 8 0 = true := by decide +kernel
theorem s1 : block second 8 1 = true := by decide +kernel
theorem s2 : block second 8 2 = true := by decide +kernel
theorem s3 : block second 8 3 = true := by decide +kernel
theorem s4 : block second 8 4 = true := by decide +kernel
theorem s5 : block second 8 5 = true := by decide +kernel
theorem s6 : block second 8 6 = true := by decide +kernel
theorem s7 : block second 8 7 = true := by decide +kernel
theorem s8 : block second 8 8 = true := by decide +kernel
theorem s9 : block second 8 9 = true := by decide +kernel
theorem s10 : block second 8 10 = true := by decide +kernel
theorem s11 : block second 8 11 = true := by decide +kernel
theorem s12 : block second 8 12 = true := by decide +kernel
theorem s13 : block second 8 13 = true := by decide +kernel
theorem s14 : block second 8 14 = true := by decide +kernel
theorem s15 : block second 8 15 = true := by decide +kernel
theorem s16 : block second 8 16 = true := by decide +kernel
theorem s17 : block second 8 17 = true := by decide +kernel
theorem s18 : block second 8 18 = true := by decide +kernel
theorem s19 : block second 8 19 = true := by decide +kernel

end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator.Boundary
