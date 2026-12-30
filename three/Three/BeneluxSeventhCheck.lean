import Three.BeneluxSixthCheck
import Mathlib.Data.Int.ModEq

/-!
# Two sieves for the degree-seven square-root expansion

Write the candidate square root as `polynomial A + 2*u`. The relation
A ∣ u² allows the factorization A = g c with c ∣ g ∣ u. Below 32769
we enumerate A and then g ∣ A, using a rational correction to the
constant term of the expansion. Above that cutoff we enumerate u first.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Seventh
open Fifth Sixth

def polynomial (A : ℤ) : ℤ :=
  A^7+8*A^6-32*A^5+256*A^4-2560*A^3+28672*A^2-344064*A

def check (u A : ℕ) : Bool :=
  8*(A:ℤ)^14 % ((A:ℤ)^14+16*(A:ℤ)^13-(polynomial A+2*u)^2) != 0

def multiples (A g : ℕ) : Bool :=
  let d := 28114944/(A+13)
  g^2%A != 0 || block (fun i =>
    let u := g*i
    (u%4 != 1 && u%4 != 2) || check u A)
    ((2156200-d)/g) ((2169400-d)/g+1-(2156200-d)/g)

def small (i : ℕ) : Bool :=
  let a := 129+8*i
  dividesAll (multiples a) a

def inner (u g : ℕ) : Bool :=
  g%2 == 0 || decide (g<182) || dividesAll (fun c =>
    let a := g*c
    decide (a<32769) || a%8 != 1 || check u a) g

def large (u : ℕ) : Bool :=
  (u%4 != 1 && u%4 != 2) || dividesAll (inner u) u

end ErdosWoods.Three.Benelux.Dividing.Nine.Seventh
