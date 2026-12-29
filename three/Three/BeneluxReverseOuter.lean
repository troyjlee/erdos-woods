import Three.BeneluxReverseOuterGap
import Three.BeneluxReverseOuterHeight
import Mathlib.Tactic.LinearCombination

/-!
# Endpoint fourth powers cannot coexist with three reverse squares

The difference of the outer fourth-power cofactors is 2 modulo the
middle smaller entry. Its quotient after removing 2 is small enough
for the explicit discriminant comparison.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reverse
namespace Outer

private theorem certificate {X Y A B : ℤ} (hx : 16000 ≤ X) (lt : X < Y)
    (ea : (X-1)^4 = (Y-1)*A) (eb : (X+1)^4 = (Y+1)*B)
    (rev : X ∣ Y^2) :
    ∃ d : ℤ, 0 ≤ d ∧ d*Y ≤ 9*X^2 ∧
      ((d*X+2)*Y-4*X*(X^2+1))^2 = discr X d := by
  have px : 0 < X := by omega
  have py : 0 < Y := by omega
  have hs : 100 ≤ X^2 := by nlinarith only [hx]
  have hy : 100 ≤ Y^2 := by nlinarith only [hx,lt]
  have sub : (B-A)*(Y^2-1) = 8*X*(X^2+1)*Y - 2*(X^4+6*X^2+1) := by
    linear_combination (Y+1)*ea - (Y-1)*eb
  obtain ⟨q,hq⟩ := rev
  have dv : X ∣ B-A-2 := by
    refine ⟨(B-A)*q-8*(X^2+1)*Y+2*X^3+12*X,?_⟩
    linear_combination -sub + (B-A)*hq
  obtain ⟨d,hd⟩ := dv
  have eq : (d*X+2)*(Y^2-1) = 8*X*(X^2+1)*Y - 2*(X^4+6*X^2+1) := by
    linear_combination sub - (Y^2-1)*hd
  have dp : 0 ≤ d := by
    by_contra! neg
    have zero := mul_nonpos_of_nonpos_of_nonneg
      (by nlinarith only [mul_le_mul_of_nonneg_right (show d ≤ -1 by omega) px.le,hx] :
        d*X+2 ≤ 0) (by omega : 0 ≤ Y^2-1)
    have gain := mul_le_mul_of_nonneg_left lt.le (by positivity : 0 ≤ 8*X*(X^2+1))
    nlinarith only [zero,gain,eq,hs,mul_le_mul_of_nonneg_right hs (sq_nonneg X)]
  refine ⟨d,dp,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (by nlinarith only [hy] : 0 < Y^2-1)
    apply le_of_mul_le_mul_left _ px
    have aux := congrArg (fun m : ℤ => m*Y) eq
    nlinarith only [aux, mul_le_mul_of_nonneg_right hs (show 0 ≤ X*Y^2 by positivity),
      mul_le_mul_of_nonneg_right hy (pow_nonneg px.le 3), pow_nonneg py.le 3,
      show 0 ≤ X^4*Y by positivity, show 0 ≤ X^2*Y by positivity]
  · unfold discr
    linear_combination (d*X+2)*eq

end Outer

theorem outer_fourths {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (hi : 2^56 ≤ y)
    (s₁ : (x+1).primeFactors = (y+1).primeFactors)
    (r₀ : x ∣ y^2) (r₁ : x+1 ∣ (y+1)^2) (r₂ : x+2 ∣ (y+2)^2) :
    ¬(y ∣ x^4 ∧ y+2 ∣ (x+2)^4) := by
  rintro ⟨a,c⟩
  have large : 16000 ≤ x := by
    by_contra! small
    have h := (Nat.le_of_dvd (Nat.pow_pos hx) a).trans (Nat.pow_le_pow_left small.le 4)
    omega
  have cost := Outer.joint (by omega) lt s₁ r₀ r₁ r₂ a c
  obtain ⟨A,ea⟩ := a
  obtain ⟨B,eb⟩ := c
  zify at ea eb
  obtain ⟨d,hd,h,eq⟩ := Outer.certificate (X:=x+1) (Y:=y+1) (A:=A) (B:=B)
    (by omega) (by omega) (by simpa using ea)
    (by simpa [add_assoc] using eb) (by exact_mod_cast r₁)
  lift d to ℕ using hd
  obtain ⟨lo,high⟩ := Outer.scales (by omega) cost (by omega) (d:=d) (by exact_mod_cast h)
  exact Outer.no_square (by omega) (by omega) (by exact_mod_cast lo) (by exact_mod_cast high) eq

#print axioms outer_fourths
end ErdosWoods.Three.Benelux.Reverse
