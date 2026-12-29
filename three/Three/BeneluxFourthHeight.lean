import Three.BeneluxFourthDifference

/-!
# A height bound from three fourth powers

For large ratios the second difference gives Y³ < 45 X⁵ with X,Y
the two centres. No common prime divisor is required.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ErdosWoods.Three.Benelux.Fourths

private theorem estimates {X Y : ℤ} (hx : 1 ≤ X) (h : 3000*X ≤ Y) :
    0 < poly X Y ∧ poly X Y ≤ 672*X^5*Y^3 + 1440*X*Y^5 := by
  have px : 0 < X := by omega
  have py : 0 < Y := by omega
  have xy : X ≤ Y := by omega
  have e₀ := mul_le_mul_of_nonneg_left xy (by positivity : 0 ≤ X^7)
  have e₁ := mul_le_mul_of_nonneg_left xy (by positivity : 0 ≤ X^6*Y)
  have e₂ := mul_le_mul_of_nonneg_left xy (by positivity : 0 ≤ X^5*Y^2)
  have f₀ := mul_le_mul_of_nonneg_left xy (by positivity : 0 ≤ X^4*Y)
  have f₁ := mul_le_mul_of_nonneg_left xy (by positivity : 0 ≤ X^3*Y^2)
  have f₂ := mul_le_mul_of_nonneg_left xy (by positivity : 0 ≤ X^2*Y^3)
  have f₃ := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ X*Y^4)
  have g₀ := mul_le_mul_of_nonneg_left xy (by positivity : 0 ≤ X*Y^2)
  have g₁ := mul_le_mul_of_nonneg_left xy (by positivity : 0 ≤ Y^3)
  have h₀ := mul_le_mul_of_nonneg_left (by omega : 2 ≤ Y) (by positivity : 0 ≤ Y^2)
  have h₁ := mul_le_mul_of_nonneg_left (by omega : 2 ≤ Y) (by positivity : 0 ≤ Y^3)
  have h₂ := mul_le_mul_of_nonneg_left (by omega : 2 ≤ Y) (by positivity : 0 ≤ X*Y^4)
  have h₃ := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ Y^4)
  unfold poly
  constructor
  · nlinarith only [e₀,e₁,e₂,f₁,f₂,f₃,g₁,h₂,h₃,pow_pos py 2,
      show 0 ≤ X^5*Y^3 by positivity,show 0 ≤ X^7*Y by positivity,
      show 0 ≤ X^5*Y by positivity,show 0 ≤ X^2*Y^2 by positivity]
  · nlinarith only [e₁,f₀,f₂,g₀,h₀,h₁,
      show 0 ≤ X^6*Y^2 by positivity,show 0 ≤ X^2*Y^4 by positivity,
      show 0 ≤ X^4*Y^2 by positivity,show 0 ≤ X*Y^3 by positivity,
      pow_pos px 8,pow_pos py 2]

private theorem bound {X Y R : ℤ} (hx : 1 ≤ X) (h : 3000*X ≤ Y)
    (gap : 0 < R → 16 ≤ R) (eq : R*(Y*(Y^2-1))^2 = poly X Y) :
    Y^3 < 45*X^5 := by
  have px : 0 < X := by omega
  have py : 0 < Y := by omega
  obtain ⟨pos,hi⟩ := estimates hx h
  have p : 0 < R := by
    by_contra! hR
    exact pos.not_ge (eq ▸ mul_nonpos_of_nonpos_of_nonneg hR (sq_nonneg _))
  have r := mul_le_mul_of_nonneg_right (gap p) (sq_nonneg (Y*(Y^2-1)))
  have a := mul_le_mul_of_nonneg_left h (pow_pos py 5).le
  have b := mul_le_mul_of_nonneg_left (by omega : 10 ≤ Y) (pow_pos py 4).le
  have c := mul_le_mul_of_nonneg_left (by omega : 10 ≤ Y) (pow_pos py 5).le
  apply lt_of_mul_lt_mul_right _ (pow_pos py 3).le
  nlinarith only [eq,hi,r,a,b,c,pow_pos py 2,pow_pos py 6]

theorem ratio {x y : ℕ} (wide : 3000*(x+1) ≤ y+1)
    (a : y ∣ x^4) (b : y+1 ∣ (x+1)^4) (c : y+2 ∣ (x+2)^4) :
    (y+1)^3 < 45*(x+1)^5 := by
  obtain ⟨R,h,eq⟩ := certificate a b c
  exact_mod_cast bound (by omega) (by exact_mod_cast wide) h eq

theorem height {x y : ℕ} (hi : 100000000 ≤ y)
    (a : y ∣ x^4) (b : y+1 ∣ (x+1)^4) (c : y+2 ∣ (x+2)^4) :
    (y+1)^3 < 45*(x+1)^5 := by
  by_cases h : 3000*(x+1) ≤ y+1
  · exact ratio h a b c
  have big : 45*(x+1)^2 ≥ 3000^3 := by
    have p : 30000 ≤ x+1 := by omega
    have t := Nat.pow_le_pow_left p 2
    omega
  calc
    _ < (3000*(x+1))^3 := Nat.pow_lt_pow_left (by omega) (by decide)
    _ = 3000^3*(x+1)^3 := mul_pow _ _ _
    _ ≤ (45*(x+1)^2)*(x+1)^3 := Nat.mul_le_mul_right _ big
    _ = _ := by ring

theorem start {x y : ℕ} (hi : 100000000 ≤ y)
    (a : y ∣ x^4) (b : y+1 ∣ (x+1)^4) (c : y+2 ∣ (x+2)^4) :
    y^3 < 46*x^5 := by
  have e := height hi a b c
  have hx : 1000 ≤ x := by
    by_contra! low
    have u := Nat.pow_le_pow_left (show x+1 ≤ 1000 by omega) 5
    have l := Nat.pow_le_pow_left (show 100000000 ≤ y+1 by omega) 3
    omega
  have f := Nat.pow_le_pow_left (show 1000*(x+1) ≤ 1001*x by omega) 5
  have t := Nat.pow_le_pow_left (Nat.le_succ y) 3
  nlinarith only [e,t,f,Nat.zero_le (x^5)]

#print axioms height
#print axioms start
end ErdosWoods.Three.Benelux.Fourths
