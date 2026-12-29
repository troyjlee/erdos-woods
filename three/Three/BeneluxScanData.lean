import Three.BeneluxTightDivisors

/-!
# Row generation for reverse exponent 43

Trial division up to 59 suffices for all bases through 3530. Accumulate
the prime powers in decreasing order so the cap prunes the largest
factors first. Both the small-base and large-height alternatives are
bounded before generating divisors, and tested exactly afterwards.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Search43

namespace Trial

def odd (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | fuel+1, k =>
    if Nat.ble (n+1) (k*k) then n
    else if Nat.beq (n%k) 0 then k
    else odd n fuel (k+2)

def least (n : ℕ) := if Nat.beq (n%2) 0 then 2 else odd n 29 3

def insert (p : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(p,1)]
  | (q,k)::ps =>
    if Nat.beq p q then (q,k+1)::ps else (p,1)::(q,k)::ps

def collect : ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _, ps => ps
  | fuel+1, n, ps =>
    if Nat.ble 2 n then collect fuel (n / least n) (insert (least n) ps) else ps

def divisors (a cap : ℕ) : List ℕ :=
  if Nat.ble 1 cap then Tight.enumerateAt 41 cap (collect 11 a []) 1 else []

/-- Append generated rows in one traversal, avoiding intermediate lists. -/
def branch {α : Type} (f : ℕ → List α → List α) (p cap : ℕ) : ℕ → ℕ → List α → List α
  | 0, _, acc => acc
  | n+1, a, acc => bif Nat.ble a cap then f a (branch f p cap n (a*p) acc) else acc

def walk {α : Type} (cap : ℕ) (f : ℕ → Option α) : List (ℕ × ℕ) → ℕ → List α → List α
  | [], a, acc => match f a with
    | some x => x::acc
    | none => acc
  | (p,k)::ps, a, acc => branch (walk cap f ps) p cap (41*k+1) a acc

def emits {α : Type} (a cap : ℕ) (f : ℕ → Option α) : List α :=
  bif Nat.ble 1 cap then walk cap f (collect 11 a []) 1 [] else []

end Trial

def squareCap (a i : ℕ) : ℕ :=
  max ((2^119-1)/(a^14*i^56)) (if Nat.ble (a*i) 21 then (2^91-1)/i^42 else 0)

def cubeCap (c j : ℕ) : ℕ :=
  max ((2^77-1)/(c^6*j^24)) (if Nat.ble (c^2*j) 820 then (2^69-1)/j^21 else 0)

def square (a i d : ℕ) : ℕ × ℕ :=
  let r := a^42 / d
  (a*r, a*r^2*i)

def cube (c j e : ℕ) : ℕ := c^2*(c^42 / e)^3*j

def admitSquare (a i d : ℕ) : Bool :=
  let k := (square a i d).2
  let r := d*i^42
  Nat.ble (2^47) k && Nat.ble k (2^654-1) &&
    (Nat.ble (k*r^8) (2^710-1) || (Nat.ble k (2^193-1) && Nat.ble r (2^91-1)))

def admitCube (c j e : ℕ) : Bool :=
  let l := cube c j e
  let s := e^2*j^42
  Nat.ble (2^114) l && Nat.ble l (2^1495-1) &&
    (Nat.ble (l*s^12) (2^1603-1) || (Nat.ble l (2^414-1) && Nat.ble s (2^137-1)))

def squares (a : ℕ) : List (ℕ × ℕ) :=
  [1,2,3,4].flatMap fun i =>
    Trial.emits a (squareCap a i) fun d =>
      bif admitSquare a i d then some (square a i d) else none

def cubes (c : ℕ) : List ℕ :=
  [1,2,3,4,5,6,7,8,9].flatMap fun j =>
    Trial.emits c (cubeCap c j) fun e =>
      bif admitCube c j e then some (cube c j e) else none

end ErdosWoods.Three.Benelux.Search43
