import Mathlib.Data.Nat.ModEq

/-! # Finite tests for the prime powers of the smaller center -/

set_option autoImplicit false
namespace ErdosWoods.Three.PowerRemainder

def run (L P T i : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 =>
    Nat.ble T (Nat.pow P (Nat.mul 5 (Nat.succ i))) ||
    (!Nat.beq (Nat.mod (Nat.mul 2 L)
      (Nat.mod (Nat.mul 2 (Nat.pow P i)) (Nat.sub L 1))) 0 &&
    run L P T (Nat.succ i) n)

def check (X P : ℕ) : Bool :=
  let T := Nat.mul (Nat.pow 2 147) (Nat.pow X 13)
  Nat.ble X 1000 || Nat.ble T (Nat.pow P 45) ||
    run (Nat.pow X 2) P T 3 290

def column (P q m : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 =>
    let X := Nat.mul P (Nat.pow q m)
    Nat.ble (Nat.pow 2 80) X || (check X P && column P q (Nat.succ m) n)

def pair (p q e : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 =>
    let P := Nat.pow p e
    Nat.ble (Nat.pow 2 27) P || (column P q 1 80 && pair p q (Nat.succ e) n)

def primes : List ℕ := [
  2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,
  59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,
  137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,
  227,229,233,239,241,251]

def row (p : ℕ) : Bool :=
  primes.all (fun q => Nat.beq p q || pair p q 1 27)

end ErdosWoods.Three.PowerRemainder
