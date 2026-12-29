import Three.BeneluxTightForm

/-!
# The simultaneous quotient test

The square column has decreasing parameter A and reduced smaller
entry r. The cube column has decreasing parameter C. The distance
between the columns is d, and K and L are their forward quotients.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Tight

structure Joint (A r C d K L X : ℕ) : Prop where
  square : A ≤ 52
  cube : C ≤ 146
  D : d = 1 ∨ d = 2
  cop : A.Coprime C
  first : d*L % A = d^3 % A
  second : d*K % C = d^2 % C ∨ (d*K+d^2) % C = 0
  close : K^2 ≤ 4*L
  low : L/K ≤ X+7
  high : X ≤ L/K+7
  hit : A*r ∣ X
  kl : 2^47 ≤ K
  ku : K < 2^300
  ll : 2^114 ≤ L
  lu : L < 2^695
  wide : 8 ≤ L/K

end ErdosWoods.Three.Benelux.Tight
