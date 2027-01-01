import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Prime.Basic

/-! # Testing small larger centers when the multiplier is large

For a fixed prime power V the bounds on X V and on s give two
independent upper bounds for X. Test multiples of p up to the smaller
bound, retaining the exceptional center 4304 for an endpoint check.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.ShortCenter

def step (p : ℕ) := if p=2 then 8 else p

def cutoff (V : ℕ) := min ((V/2^22+1).sqrt) (3*2^72/V)

def test (X V : ℕ) : Bool :=
  Nat.ble X 1000 || Nat.beq X 4304 ||
  !Nat.beq (Nat.mod (Nat.mul 2 (Nat.sub V 1)) (Nat.sub (Nat.pow X 2) 1)) 0 ||
  Nat.beq (Nat.mod (Nat.pow X 8) V) 0

def range (d V m i : ℕ) : ℕ → Bool
| 0 => !Nat.ble i m || test (Nat.mul d i) V
| n+1 => range d V m i n && range d V m (Nat.add i (Nat.pow 2 n)) n

def block (p j : ℕ) : Bool :=
  let V := Nat.pow p j
  let m := cutoff V / step p
  range (step p) V m 0 (m.log2+1)

def row (p : ℕ) : Bool :=
  if p.Prime then (List.range 55).all (fun k => block p (k+9)) else true

end ErdosWoods.Three.ShortCenter
