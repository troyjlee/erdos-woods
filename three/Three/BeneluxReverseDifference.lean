import Three.Benelux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Differences of the two forward cubic quotients

For i < j in the three-term window let A and B be the exact quotients of
the smaller cubes by their partners. Their difference is positive and
small. Reducing the two identities at the gcd of the missing position
controls that gcd, apart from an exceptional difference of three which
is itself impossible.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reverse

private theorem small {x y a : ℕ} (hx : 0 < x) (lt : x < y)
    (e : x^3 = y*a) : a < x^2 := by
  apply Nat.lt_of_mul_lt_mul_left (a := y)
  rw [←e, pow_succ', pow_two]
  exact Nat.mul_lt_mul_of_pos_right lt (Nat.mul_pos hx hx)

/-- A bound for differences of forward cubic quotients at arbitrary separation. -/
theorem difference {x y a b s : ℕ} (hx : 0 < x) (lt : x < y) (hs : 0 < s)
    (ea : x^3 = y*a) (eb : (x+s)^3 = (y+s)*b) :
    ∃ t : ℕ, 0 < t ∧ b = a + t ∧ (y+s)*t < 3*s*(x+s)^2 := by
  have h := small hx lt ea
  have ab : a < b := by
    by_contra! le
    nlinarith only [Nat.mul_le_mul_left (y+s) le, ea, eb,
      Nat.mul_lt_mul_of_pos_left h hs, Nat.zero_le (x*s^2), Nat.zero_le (s^3),
      Nat.zero_le (x^2*s)]
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le ab.le
  refine ⟨t,by omega,rfl,?_⟩
  nlinarith only [ea, eb, Nat.zero_le (s*a), Nat.zero_le (x*s^2), Nat.pow_pos hs (n:=3)]

/-- The one exceptional difference for adjacent quotients cannot occur. -/
theorem not_three {x y a : ℕ} (hx : 1 < x) (lt : x < y)
    (ea : x^3 = y*a) (eb : (x+1)^3 = (y+1)*(a+3)) : False := by
  have sa := small (by omega) lt ea
  have eq : 3*y + a + 2 = 3*x^2 + 3*x := by nlinarith only [ea,eb]
  have al : a < x := by
    by_contra! le
    zify at le hx eq ea sa
    have h₁ : 0 ≤ 3*(x:ℤ)^2 + 3*x - 2 - a - x := by omega
    have h₂ : 2*(x:ℤ) < 2*(x:ℤ)^2 := by nlinarith only [hx]
    have h₃ := mul_nonneg (sub_nonneg.mpr le) h₁
    nlinarith only [h₂,h₃,ea,congrArg (fun n : ℤ => (a:ℤ)*n) eq]
  have yl : y ≤ x^2 + x := by omega
  have h' := Nat.mul_le_mul_right a yl
  nlinarith only [h',ea,Nat.mul_le_mul_left (x^2 + x) (show a+1 ≤ x from al),hx]

private theorem residue {x y i k a g : ℕ} (gx : g ∣ x+k) (gy : g ∣ y+k)
    (e : (x+i)^3 = (y+i)*a) :
    (g : ℤ) ∣ ((i:ℤ)-k)^3 - ((i:ℤ)-k)*a := by
  obtain ⟨r,hr⟩ := gx
  obtain ⟨s,hs⟩ := gy
  refine ⟨(s:ℤ)*a-r*((x+i:ℤ)^2+(x+i:ℤ)*(i-k:ℤ)+(i-k:ℤ)^2),?_⟩
  zify at hr hs e
  linear_combination e + (a:ℤ)*hs - ((x+i:ℤ)^2+(x+i:ℤ)*(i-k:ℤ)+(i-k:ℤ)^2)*hr

private theorem abs_bound {g : ℕ} {z : ℤ} (dvd : (g:ℤ) ∣ z) (ne : z ≠ 0) :
    g ≤ z.natAbs := by
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr ne) (by simpa using Int.natAbs_dvd_natAbs.mpr dvd)

/-- At the missing left endpoint the difference is congruent to 3
after clearing a factor 2. -/
theorem left {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (ha : y+1 ∣ (x+1)^3) (hb : y+2 ∣ (x+2)^3) :
    y * x.gcd y ≤ 6*(x+2)^2 + 6*y := by
  obtain ⟨a,ea⟩ := ha
  obtain ⟨b,eb⟩ := hb
  obtain ⟨t,ht,rfl,upper⟩ := difference (Nat.succ_pos x) (Nat.succ_lt_succ lt) (s:=1)
    (by decide) ea eb
  have ne : t ≠ 3 := fun h => not_three (Nat.succ_lt_succ hx) (Nat.succ_lt_succ lt) ea (h ▸ eb)
  have gx : x.gcd y ∣ x+0 := Nat.gcd_dvd_left _ _
  have gy : x.gcd y ∣ y+0 := Nat.gcd_dvd_right _ _
  obtain ⟨r,hr⟩ := residue gx gy ea
  obtain ⟨s,hs⟩ := residue gx gy eb
  have dv : (x.gcd y : ℤ) ∣ 2*((t:ℤ)-3) := by
    refine ⟨2*r-s,?_⟩
    norm_num at hr hs
    linear_combination 2*hr-hs
  have h := abs_bound dv (by omega)
  have h' : x.gcd y ≤ 2*t+6 := by omega
  nlinarith only [Nat.mul_le_mul_left y h',upper,ht]

/-- The missing middle gcd divides the difference itself. -/
theorem middle {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (ha : y ∣ x^3) (hb : y+2 ∣ (x+2)^3) :
    y * (x+1).gcd (y+1) ≤ 6*(x+2)^2 + 6*y := by
  obtain ⟨a,ea⟩ := ha
  obtain ⟨b,eb⟩ := hb
  obtain ⟨t,ht,rfl,upper⟩ := difference hx lt (s:=2) (by decide) ea eb
  have gx := Nat.gcd_dvd_left (x+1) (y+1)
  have gy := Nat.gcd_dvd_right (x+1) (y+1)
  obtain ⟨r,hr⟩ := residue (i:=0) gx gy ea
  obtain ⟨s,hs⟩ := residue gx gy eb
  have dv : ((x+1).gcd (y+1) : ℤ) ∣ (t:ℤ) := by
    refine ⟨-r-s,?_⟩
    norm_num at hr hs
    linear_combination -hr-hs
  have h := abs_bound dv (by omega)
  have h' : (x+1).gcd (y+1) ≤ t := by omega
  nlinarith only [Nat.mul_le_mul_left y h',upper,ht,hx,lt]

/-- At the missing right endpoint the correction has the opposite sign. -/
theorem right {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (ha : y ∣ x^3) (hb : y+1 ∣ (x+1)^3) :
    y * (x+2).gcd (y+2) ≤ 6*(x+2)^2 + 6*y := by
  obtain ⟨a,ea⟩ := ha
  obtain ⟨b,eb⟩ := hb
  obtain ⟨t,ht,rfl,upper⟩ := difference hx lt (s:=1) (by decide) ea eb
  have gx := Nat.gcd_dvd_left (x+2) (y+2)
  have gy := Nat.gcd_dvd_right (x+2) (y+2)
  obtain ⟨r,hr⟩ := residue (i:=0) gx gy ea
  obtain ⟨s,hs⟩ := residue gx gy eb
  have dv : ((x+2).gcd (y+2) : ℤ) ∣ 2*((t:ℤ)+3) := by
    refine ⟨2*s-r,?_⟩
    norm_num at hr hs
    linear_combination 2*hs-hr
  have h := abs_bound dv (by omega)
  have h' : (x+2).gcd (y+2) ≤ 2*t+6 := by omega
  nlinarith only [Nat.mul_le_mul_left y h',upper,ht,hx]

#print axioms left
#print axioms middle
#print axioms right
end ErdosWoods.Three.Benelux.Reverse
