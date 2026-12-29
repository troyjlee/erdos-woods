import Three.BeneluxScoreClasses

/-!
# Residue certificates with no bound on the larger start

A code packs a modulus m followed by three masks of m bits. For n=x+i
the corresponding mask contains n modulo m and is closed under multiplication
by the squares of divisors of n. It therefore contains n z² whenever the
primes of z divide n. A candidate squarefree class d of the quotient then
restricts the larger entry to d times these residues.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared.Scan

def factors (n : ℕ) : List ℕ :=
  (List.range 32).flatMap fun d => if n%d == 0 then [d,n/d] else []

def choices (n : ℕ) : List ℕ :=
  (factors n).filter fun d => [2,3,5,7,11,13,17,19,23,29,31].all fun k => !(d%(k*k)==0)

def mask (code i : ℕ) := (code / 1024) >>> ((code%1024)*i)

def vals (code i : ℕ) : List ℕ :=
  (List.range (code%1024)).filter ((mask code i).testBit ·)

def closed (x code i : ℕ) : Bool :=
  let m := code%1024
  let n := x+i
  m != 0 && (mask code i).testBit (n%m) &&
    (vals code i).all fun v => (factors n).all fun p =>
      (mask code i).testBit (v*p^2%m)

def rejects (a b c code : ℕ) : Bool :=
  let m := code%1024
  (vals code 0).all fun u => (vals code 1).all fun v =>
    (u*a+1)%m != v*b%m || (vals code 2).all fun w => (u*a+2)%m != w*c%m

def clear (x : ℕ) (rows : List ℕ) : Bool :=
  (rows.all fun q => closed x q 0 && closed x q 1 && closed x q 2) &&
  (choices x).all fun a => (choices (x+1)).all fun b =>
    a==b || (choices (x+2)).all fun c =>
      a==c || b==c || Nat.gcd a c != 1 || rows.any (rejects a b c)

def batch : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | x, r::rs => clear x r && batch (x+1) rs

end ErdosWoods.Three.Benelux.Shared.Scan
