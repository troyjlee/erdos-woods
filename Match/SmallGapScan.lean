import Match.RepeatedCofactorScan

/-!
# A multiplier search for a prime power center quotient

Test the gap equation with no assumption about how many primes divide
the cofactor of the smaller center. The product tree of exponents and
the square residue filters are shared with the larger-center search.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.SmallGap
open RepeatedCofactor

def step (p : ℕ) := if p=2 then 128 else p^2

def first (p : ℕ) := 28/(p.log2+1)
def last (p : ℕ) := if p=3 then 267 else 423/p.log2
def depth (p : ℕ) := (last p-first p).log2+1

def test (p j s : ℕ) : ℕ → Bool
| 0 => !Nat.beq (Nat.mod (num p j) s) 0 ||
    (let a := Nat.succ (Nat.div (num p j) s)
     Nat.ble a (1000^2) || !candidate a || !Nat.beq (Nat.pow a.sqrt 2) a ||
       Nat.beq (Nat.pow a 2) (Nat.pow p j))
| n+1 => !Nat.beq (Nat.mod (product p j (n+1)) s) 0 ||
    (test p j s n && test p (Nat.add j (Nat.pow 2 n)) s n)

def segment (p t : ℕ) : ℕ → Bool
| 0 =>
    let s := Nat.add 2 (Nat.mul (step p) t)
    Nat.ble s 1154 || Nat.ble (2^23) s || test p (first p) s (depth p)
| n+1 => segment p t n && segment p (Nat.add t (Nat.pow 2 n)) n

def size (p : ℕ) := ((2^23-3)/step p).log2+1

def clear (p : ℕ) : Bool :=
  if p.Prime then segment p 0 (size p) else true

end ErdosWoods.Three.SmallGap
