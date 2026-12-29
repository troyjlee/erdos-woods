import Three.BeneluxTightDivisors

/-!
# Joint traversal for the reverse cap 42

Before generating divisors, prune by bounds separately derived in
each alternative of the residual test. The output then passes the
full quotient and residual filters, followed by the two congruences.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Next.Traversal

def cubeCap (c j : ℕ) : ℕ :=
  (min ((2^64-1)/j^20)
    (max ((2^81-1)/(c^9*j^25))
      (if Nat.ble (c^2*j) 550 then (2^74-1)/(c^4*j^22) else 0)))

def squareCap (a i : ℕ) : ℕ :=
  (min ((2^84-1)/i^41)
    (max ((2^145-1)/(a^27*i^68))
      (if Nat.ble (a*i) 15 then (2^111-1)/(a^10*i^51) else 0)))

def square (a i d : ℕ) : ℕ × ℕ :=
  let r := a^41 / d
  (a*r, a*r^2*i)

def cube (c j e : ℕ) := c^2*(c^41 / e)^3*j

def admitSquare (a i d : ℕ) : Bool :=
  let k := (square a i d).2
  let r := d*i^41
  Nat.ble (2^47) k && Nat.ble k (2^414-1) &&
    (Nat.ble (k*r^5) (2^434-1) || (Nat.ble k (2^186-1) && Nat.ble (k*r^10) (2^886-1)))

def admitCube (c j e : ℕ) : Bool :=
  let l := cube c j e
  let s := e^2*j^41
  Nat.ble (2^114) l && Nat.ble l (2^946-1) &&
    (Nat.ble (l*s^8) (2^1045-1) || (Nat.ble l (2^404-1) && Nat.ble (l*s^16) (2^2135-1)))

def squares (a : ℕ) : List (ℕ × ℕ) :=
  [1,2,3,4].flatMap fun i =>
    if Nat.ble (a*i) 34 then
      ((Tight.divisors40 a (squareCap a i)).filter (admitSquare a i)).map (square a i)
    else []

def cubes (c : ℕ) : List ℕ :=
  [1,2,3,4,5,6,7,8].flatMap fun j =>
    if Nat.ble (c^2*j) (211^2) then
      ((Tight.divisors40 c (cubeCap c j)).filter (admitCube c j)).map (cube c j)
    else []

def first (a d l : ℕ) : Bool := Nat.beq (d*l % a) (d^3 % a)

def second (c d k : ℕ) : Bool :=
  Nat.beq (d*k % c) (d^2 % c) || Nat.beq ((d*k+d^2) % c) 0

def clear (m k l : ℕ) : Bool :=
  Nat.ble (4*l+1) (k*k) || Nat.ble 15 ((l/k+7) % m)

def atGap (a c d : ℕ) (ks : List (ℕ × ℕ)) (ls : List ℕ) : Bool :=
  let right := ls.filter (first a d)
  ks.all fun u => !second c d u.2 || right.all (clear u.1 u.2)

def pair (a c : ℕ) : Bool :=
  !(Nat.beq (a.gcd c) 1) ||
    (atGap a c 1 (squares a) (cubes c) && atGap a c 2 (squares a) (cubes c))

def check (c : ℕ) : Bool := (List.range 33).all fun i => pair (i+2) c

end ErdosWoods.Three.Benelux.Next.Traversal
