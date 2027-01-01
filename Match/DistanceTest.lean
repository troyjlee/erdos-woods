import Match.RemainderTest
import Match.AdjacentScan

/-! # Checking odd coefficients near powers of two

In the forward direction the entire odd prime power is known, so
the tests only need its value. In the reverse direction we recover
the base of a putative perfect power one binary digit at a time.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 24000000
namespace ErdosWoods.Three.OddDistance
open PowerRemainder

def root (y k a : ℕ) : ℕ → ℕ
  | 0 => a
  | d+1 =>
    let b := Nat.add a (Nat.pow 2 d)
    root y k (if Nat.ble (Nat.pow b k) y then b else a) d

def steps (P q i : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 =>
    let Q := Nat.pow q i
    let X := Nat.mul P Q
    Nat.ble (Nat.pow 2 100) X ||
      ((Nat.beq X 4304 || (check X P && check X Q)) && steps P q (Nat.succ i) n)

def forward (Q : ℕ) : Bool := Nat.ble Q 255 || steps Q 2 1 100

def reverse (P n t : ℕ) : Bool :=
  let y := Nat.div n t
  Nat.ble y 255 || !Nat.beq (Nat.mul t y) n || !Nat.beq (Nat.mod y 2) 1 ||
  Adjacent.every (fun k =>
    !Nat.ble (Nat.pow 256 k) y ||
    (let r := if Nat.beq k 1 then y else root y k 0 100
     !Nat.beq (Nat.pow r k) y || steps P r 1 12)) 12

def sweep (t c : ℕ) : Bool := Adjacent.every (fun h =>
  let P := Nat.pow 2 h
  forward (Nat.add (Nat.mul t P) c) && forward (Nat.sub (Nat.mul t P) c) &&
  reverse P (Nat.add P c) t && reverse P (Nat.sub P c) t) 100

end ErdosWoods.Three.OddDistance
