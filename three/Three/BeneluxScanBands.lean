import Three.BeneluxScanData

/-!
# Search for a simultaneous pair at reverse exponent 43

Reject entire ranges by comparing the sizes of the two quotients.
Apply congruences before evaluating the final remainder.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Search43.Scan

def first (a d l : ℕ) := Nat.beq (d*l % a) (d^3 % a)

def second (c d k : ℕ) :=
  Nat.beq (d*k % c) (d^2 % c) || Nat.beq ((d*k+d^2) % c) 0

def clear (m k l : ℕ) :=
  Nat.ble (4*l+1) (k*k) || Nat.ble 15 ((l/k+7) % m)

def atGap (a c d : ℕ) (ks : List (ℕ × ℕ)) (ls : List ℕ) :=
  let right := ls.filter (first a d)
  ks.all fun u => !second c d u.2 || right.all (clear u.1 u.2)

def pair (a c : ℕ) (ks : List (ℕ × ℕ)) :=
  !(Nat.beq (a.gcd c) 1) ||
    (atGap a c 1 ks (cubes c) && atGap a c 2 ks (cubes c))

def window (lo hi a k : ℕ) :=
  (Nat.ble lo 28 || Nat.ble (a^525*lo^700) (2^1112*k^17)) && Nat.ble (k^9*a^75) (2^151*hi^540)

def possible (lo hi a : ℕ) :=
  (Nat.ble lo 28 || Nat.ble (lo^700) (2^1146*a^920)) &&
    (Nat.ble a 21 || Nat.ble (a^1095) (2^2281*hi^540))

def band (lo hi a : ℕ) :=
  let ks := (squares a).filter fun u => window lo hi a u.2
  !possible lo hi a || ks.isEmpty ||
    (List.range (hi+1-lo)).all fun t => pair a (lo+t) ks

def block (lo hi : ℕ) := (List.range 231).all fun t => band lo hi (t+2)

end ErdosWoods.Three.Benelux.Search43.Scan
