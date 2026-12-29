import Three.BeneluxExterior

/-!
# The first size test

At n = 1 and k = 0, the two forms are negatives of each other.
Clearing the two gcds gives exactly the square of the gap.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reduced
open Shared

theorem first_forms (a b : ℕ) :
    lower_form a b 1 0 = -upper_form a b 1 0 ∧
    ((a^2).gcd b : ℤ) * ((a+1)^2).gcd (b+1) * upper_form a b 1 0 = ((b:ℤ)-a)^2 := by
  unfold lower_form upper_form
  simp only [pow_one,pow_zero,one_mul,show 1+(0+1) = (2:ℕ) by decide]
  constructor
  · ring
  let g := (a^2).gcd b
  let h := ((a+1)^2).gcd (b+1)
  let u := low (a^2) b
  let v := high (a^2) b
  let w := low ((a+1)^2) (b+1)
  let z := high ((a+1)^2) (b+1)
  have gu : (g:ℤ)*u = (a:ℤ)^2 := by exact_mod_cast low_mul (a^2) b
  have gv : (g:ℤ)*v = b := by exact_mod_cast high_mul (a^2) b
  have hw : (h:ℤ)*w = ((a:ℤ)+1)^2 := by exact_mod_cast low_mul ((a+1)^2) (b+1)
  have hz : (h:ℤ)*z = (b:ℤ)+1 := by exact_mod_cast high_mul ((a+1)^2) (b+1)
  change (g:ℤ)*h*(u*z-(w:ℤ)*v+(v:ℤ)*z) = _
  calc
    _ = ((g:ℤ)*u)*(h*z) - ((h:ℤ)*w)*(g*v) + ((g:ℤ)*v)*(h*z) := by ring
    _ = _ := by rw [gu,gv,hw,hz];ring

example : upper_form 75 1215 1 0 = 95 ∧ lower_form 75 1215 1 0 = -95 ∧
    oddGcd 75 1215 = 15 ∧ oddGcd 76 1216 = 19 := by decide +kernel

#print axioms first_forms
end ErdosWoods.Three.Benelux.Reduced
