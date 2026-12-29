import Three.BeneluxTightDivisors

/-!
# Traversal of paired small bases

The residual powers impose separate upper bounds for D at each I,
and for E at each J. Filter each list by its own height window and
the opposite congruence before comparing the remaining quotient pairs.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Tight.Traversal

def square (a i d : ℕ) : ℕ × ℕ :=
  let r := a^40 / d
  (a*r, a*r^2*i)

def cube (c j e : ℕ) := c^2*(c^40 / e)^3*j

def admitSquare (a i d : ℕ) : Bool :=
  let k := (square a i d).2
  let r := d*i^40
  Nat.ble (2^47) k && Nat.ble k (2^300-1) &&
    (Nat.ble (k*r^4) (2^340-1) || (Nat.ble k (2^180-1) && Nat.ble (k*r^6) (2^520-1)))

def admitCube (c j e : ℕ) : Bool :=
  let l := cube c j e
  let s := e^2*j^40
  Nat.ble (2^114) l && Nat.ble l (2^695-1) &&
    (Nat.ble (l*s^6) (2^766-1) || (Nat.ble l (2^400-1) && Nat.ble (l*s^9) (2^1174-1)))

def squares (a : ℕ) : List (ℕ × ℕ) :=
  [1,2,3,4].flatMap fun i =>
    if Nat.ble (a*i) 16 then
      ((divisors a ((2^81-1)/i^40)).filter (admitSquare a i)).map (square a i)
    else []

def cubes (c : ℕ) : List ℕ :=
  [1,2,3,4,5,6,7,8].flatMap fun j =>
    if Nat.ble (c^2*j) (58^2) then
      ((divisors c ((2^61-1)/j^20)).filter (admitCube c j)).map (cube c j)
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

def check (c : ℕ) : Bool := (List.range 15).all fun i => pair (i+2) c

end ErdosWoods.Three.Benelux.Tight.Traversal
