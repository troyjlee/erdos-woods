import Three.BeneluxVietaDescent
import Three.BeneluxVietaOrbit
import Three.BeneluxEightZero

/-!
# A covered square on the positive Vieta conic

The one exceptional positive coordinate left by the orbit argument
is a product of three consecutive positive integers. It cannot be a
square, since the product of the two endpoints is coprime to the
middle integer and lies strictly between consecutive squares.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta

theorem nonsquare_three {z X : ℕ} (hz : 0 < z)
    (e : X^2=z*(z+2)*(z+1)) : False := by
  have co : (z*(z+2)).Coprime (z+1) :=
    Nat.Coprime.mul_left (by simp) (show (z+1).Coprime (z+1+1) by simp).symm
  obtain ⟨t,ht⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr co.gcd_eq_one) e.symm
  rcases le_or_gt t z with l | l
  · nlinarith only [ht,hz,Nat.pow_le_pow_left l 2]
  · nlinarith only [ht,Nat.pow_le_pow_left (show z+1≤t by omega) 2]

theorem covered_square {z v : ℤ} {X : ℕ} (xp : 0<X) (hz : 0<z)
    (h : Law z (X^2 : ℤ) v) (hv : v ≠ 0) (cv : Covers (X^2 : ℤ) (N (X^2 : ℤ) v)) :
    (X^2 : ℤ) ∣ N (X^2 : ℤ) v := by
  have pos : 0 < (X^2 : ℤ) := by positivity
  have big : 3 ≤ (z+2).natAbs := by omega
  rcases descend h (.inl hz) with r|⟨n,eu,ev⟩|⟨n,ev,eu⟩
  · exact r.divides cv
  · rw [eu,ev] at cv ⊢
    rcases Nat.even_or_odd n with ⟨m,hm⟩|⟨m,hm⟩
    · rw [←two_mul] at hm; subst n
      exact (divide_even (z:=z) (n:=m)).1 cv
    · subst n
      have short := U.short big ((cover_odd (z:=z) (n:=m)).1 cv)
      exfalso
      rw [eu,(orbit_odd z m).1] at pos
      rcases (show m=0 ∨ m=1 ∨ m=2 by omega) with rfl|rfl|rfl
      · simp [U] at pos
      · simp only [U] at pos
        nlinarith
      · simp only [U] at pos
        have g : 0 < (z+2)*(z+2)-1-(z+2) := by nlinarith
        have f := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hz)
          (show 0<z+2 by omega)) g
        norm_num at pos
        linarith only [pos,f]
  · rw [eu,ev] at cv ⊢
    rcases Nat.even_or_odd n with ⟨m,hm⟩|⟨m,hm⟩
    · rw [←two_mul] at hm; subst n
      exact (divide_even (z:=z) (n:=m)).2 cv
    · subst n
      have short := U.short big ((cover_odd (z:=z) (n:=m)).2 cv)
      exfalso
      rcases (show m=0 ∨ m=1 by omega) with rfl|rfl
      · exact hv (by rw [ev];rfl)
      rw [(orbit_odd z 1).2] at eu
      simp only [U] at eu
      apply nonsquare_three (X:=X) (z:=z.toNat) (by omega)
      zify
      rw [Int.toNat_of_nonneg hz.le]
      linarith only [eu]

#print axioms covered_square
end ErdosWoods.Three.Benelux.Vieta
