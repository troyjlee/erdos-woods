import Three.BeneluxReverseStencil
import Mathlib.Data.Int.ModEq

/-!
# Three congruences for the cubic-quartic difference

At the unused column k the defect is congruent to its formal value
at x = y = −k, up to the two offset denominators. At each used column,
the common part of its cofactor and gcd divides a polynomial in the
defect and signed separation alone.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reverse

private theorem offset {x y i k a g n : ℕ} (gx : g ∣ x+k) (gy : g ∣ y+k)
    (e : (x+i)^n = (y+i)*a) :
    (g:ℤ) ∣ ((i:ℤ)-k)*a - ((i:ℤ)-k)^n := by
  have hx : ((x:ℤ)+i) ≡ ((i:ℤ)-k) [ZMOD (g:ℤ)] := by
    symm
    rw [Int.modEq_iff_dvd, show (x:ℤ)+i-(i-k) = x+k by ring]
    exact_mod_cast gx
  have hy : ((y:ℤ)+i) ≡ ((i:ℤ)-k) [ZMOD (g:ℤ)] := by
    symm
    rw [Int.modEq_iff_dvd, show (y:ℤ)+i-(i-k) = y+k by ring]
    exact_mod_cast gy
  have aux := (hx.pow n).symm
  zify at e
  rw [e] at aux
  exact Int.modEq_iff_dvd.mp (aux.trans (hy.mul_right a))

def expected (i j k : ℕ) : ℤ :=
  ((j:ℤ)-k)^3-((i:ℤ)-k+4*(j-i:ℤ))*((i:ℤ)-k)^2

theorem at_third {x y i j k a b g : ℕ} (gx : g ∣ x+k) (gy : g ∣ y+k)
    (ea : (x+i)^3 = (y+i)*a) (eb : (x+j)^4 = (y+j)*b) :
    (g:ℤ) ∣ ((i:ℤ)-k)*((j:ℤ)-k)*(defect x i j a b - expected i j k) := by
  obtain ⟨u,hu⟩ := offset gx gy ea
  obtain ⟨v,hv⟩ := offset gx gy eb
  obtain ⟨m,hm⟩ := gx
  zify at hm
  refine ⟨(i-k:ℤ)*v-(j-k:ℤ)*((x:ℤ)+i+4*(j-i:ℤ))*u-(i-k:ℤ)^3*(j-k:ℤ)*m,?_⟩
  unfold defect expected
  linear_combination (i-k:ℤ)*hv - (j-k:ℤ)*((x:ℤ)+i+4*(j-i:ℤ))*hu - (i-k:ℤ)^3*(j-k:ℤ)*hm

theorem at_first {x y i j a b : ℕ} (eb : (x+j)^4 = (y+j)*b) :
    (a.gcd ((x+i).gcd (y+i)) : ℤ) ∣
      ((j:ℤ)-i)*defect x i j a b - ((j:ℤ)-i)^4 := by
  let d := a.gcd ((x+i).gcd (y+i))
  have dg : d ∣ (x+i).gcd (y+i) := Nat.gcd_dvd_right _ _
  have da : d ∣ a := Nat.gcd_dvd_left _ _
  have h := offset (dg.trans (Nat.gcd_dvd_left _ _)) (dg.trans (Nat.gcd_dvd_right _ _)) eb
  rw [show (j-i:ℤ)*defect x i j a b - (j-i:ℤ)^4 =
    ((j-i:ℤ)*b-(j-i:ℤ)^4) - ((j-i:ℤ)*((x:ℤ)+i+4*(j-i:ℤ)))*a by unfold defect;ring]
  exact dvd_sub h (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr da) _)

theorem at_second {x y i j a b : ℕ} (ea : (x+i)^3 = (y+i)*a) :
    (b.gcd ((x+j).gcd (y+j)) : ℤ) ∣
      ((j:ℤ)-i)*defect x i j a b + 3*((j:ℤ)-i)^4 := by
  let d := b.gcd ((x+j).gcd (y+j))
  have dg : d ∣ (x+j).gcd (y+j) := Nat.gcd_dvd_right _ _
  have db : d ∣ b := Nat.gcd_dvd_left _ _
  have dx : d ∣ x+j := dg.trans (Nat.gcd_dvd_left _ _)
  have h := offset dx (dg.trans (Nat.gcd_dvd_right _ _)) ea
  rw [show (j-i:ℤ)*defect x i j a b + 3*(j-i:ℤ)^4 =
    ((j-i:ℤ)*b - (j-i:ℤ)*(x+j:ℤ)*a) +
      3*(j-i:ℤ)*((i-j:ℤ)*a - (i-j:ℤ)^3) by unfold defect; ring]
  have ux : (d:ℤ) ∣ (x+j:ℤ) := by exact_mod_cast dx
  exact dvd_add (dvd_sub (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr db) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ux _) _)) (dvd_mul_of_dvd_right h _)

#print axioms at_third
#print axioms at_first
#print axioms at_second
end ErdosWoods.Three.Benelux.Reverse
