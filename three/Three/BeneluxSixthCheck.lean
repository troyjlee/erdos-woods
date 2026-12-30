import Three.BeneluxTurnDivisors

/-!
# Checking the divisor test in the sixth-degree approximation

For the smaller parameters enumerate A first and g = gcd(A,u).
Only multiples of g can occur as u, and A divides g². Above the
cutoff, the approximation gives a short interval for u and we
can enumerate A as a divisor of u².
-/

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 400000000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Sixth
open Fifth Turn

def polynomial (A : ℤ) : ℤ := A^6+8*A^5-32*A^4+256*A^3-2560*A^2+28672*A

def check (u A : ℕ) : Bool :=
  8*(A:ℤ)^12 % ((A:ℤ)^12+16*(A:ℤ)^11-(polynomial A-2*u)^2) != 0

def block (p : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => p (a+n) && block p a n

def multiples (A g : ℕ) : Bool :=
  g^2%A != 0 || block (fun i => check (g*i) A) (154000/g) (173400/g+1-154000/g)

def small : Bool := block (fun i => dividesAll (multiples (129+8*i)) (129+8*i)) 0 2032

def large : Bool := block (fun u => fourth
  (fun A => decide (A<16385) || A%8 != 1 || check u A) u 2) 171730 461

theorem block_at {p : ℕ → Bool} {a n i : ℕ} (lo : a≤i) (hi : i<a+n)
    (h : block p a n = true) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [block,Bool.and_eq_true] at h
    by_cases e : i=a+n
    · rw [e];exact h.1
    exact ih (by omega) h.2

end ErdosWoods.Three.Benelux.Dividing.Nine.Sixth
