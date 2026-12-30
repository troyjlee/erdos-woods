import Mathlib.Data.Nat.Prime.Basic

/-! # Bounded trial division for the paired tenth-power scan -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Ten

def trial (n d : ℕ) : ℕ → ℕ
  | 0 => n
  | k+1 => if n%d == 0 then d else trial n (d+1) k

def times (n p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if n%p == 0 then times (n/p) p k + 1 else 0

end ErdosWoods.Three.Benelux.Dividing.Ends.Ten
