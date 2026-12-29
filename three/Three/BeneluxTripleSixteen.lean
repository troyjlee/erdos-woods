import Three.BeneluxTripleParity

/-!
# The square multiplier at crossed endpoints

Write g = gcd(X,Y). The square cap implies Y divides g², so
Y = (g²/Y) (Y/g)². At a crossed endpoint Y is 6 or 10 modulo 16.
In either case the square factor is odd, so removing it preserves
the residue of Y modulo 16.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux

private theorem strip_square {b s : ℕ}
    (r : b*s^2%16 = 6 ∨ b*s^2%16 = 10) : b%16 = b*s^2%16 := by
  have h : ∀ u v : Fin 16, u.val*v.val^2%16 = 6 ∨ u.val*v.val^2%16 = 10 →
      u.val = u.val*v.val^2%16 := by decide +kernel
  have eq : b*s^2%16 = b%16*(s%16)^2%16 := by
    rw [Nat.mul_mod, Nat.pow_mod, Nat.mul_mod_mod]
  rw [eq] at r ⊢
  exact h ⟨_,Nat.mod_lt b (by decide : 0 < 16)⟩ ⟨_,Nat.mod_lt s (by decide : 0 < 16)⟩ r

theorem crossed_multiplier {x y i j : ℕ} (hx : 0 < x) (hy : 0 < y)
    (same : ∀ n < 3, (x+n).primeFactors = (y+n).primeFactors)
    (hi : i < 3) (hj : j < 3) (sep : i+2=j ∨ j+2=i)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3)
    (cross : x%8 ≠ y%8) :
    let B := ((x+i).gcd (y+i))^2/(y+i)
    B%16 = (if i=0 then 6 else 10) ∧ 6 ≤ B := by
  intro B
  obtain ⟨_,_,_,_,_,h⟩ := crossed_square_cube hx hy same hi hj sep sq cube cross
  let g := (x+i).gcd (y+i)
  have div : y+i ∣ g^2 := by
    unfold g
    rw [←Nat.pow_gcd_pow]
    exact Nat.dvd_gcd sq (dvd_pow_self _ (by decide))
  have z : (y+i)*B = g^2 := Nat.mul_div_cancel' div
  obtain ⟨s,hs⟩ : g ∣ y+i := Nat.gcd_dvd_right _ _
  have fact : y+i = B*s^2 := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < y+i)
    rw [←mul_assoc,z,←mul_pow,←hs,pow_two]
  have m : B%16 = (y+i)%16 := by
    rw [fact]
    exact strip_square (by omega)
  have bound := Nat.mod_le B 16
  split <;> omega

#print axioms crossed_multiplier
end ErdosWoods.Three.Benelux
