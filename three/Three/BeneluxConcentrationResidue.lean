import Three.BeneluxConcentrationGap
import Mathlib.Algebra.Ring.GeomSum

/-!
# Recovering the multiplier from one large prime power

If p divides X then X²−1 is invertible modulo any power of p.
The geometric series gives the inverse of 1−X² there.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux
namespace Concentration
def residue (X p k : ℕ) : ℕ :=
  (2 * ∑ i ∈ Finset.range (9*X.factorization p+k), (X^2)^i) % p^(9*X.factorization p+k)

theorem recover {X Y V p k s : ℕ} (pr : p.Prime) (xp : 0<X) (yp : 0<Y)
    (v : Y=X*V) (dx : p∣X) (low : 2≤s) (g : 2*V+(s-2)=s*X^2)
    (sel : 10*X.factorization p ≤ Y.factorization p) (ke : k≤(tenExcess X Y).factorization p)
    (small : s < p^(9*X.factorization p+k)) : s=residue X p k := by
  have vp : 0<V := Nat.pos_of_mul_pos_left (v ▸ yp)
  have dvd : p^(9*X.factorization p+k)∣V := by
    rw [tenExcess_factorization xp yp] at ke
    rw [v,Nat.factorization_mul xp.ne' vp.ne',Finsupp.add_apply] at sel ke
    exact (pr.pow_dvd_iff_le_factorization vp.ne').mpr (by omega)
  let m := p^(9*X.factorization p+k)
  let R := ∑ i ∈ Finset.range (9*X.factorization p+k), (X^2)^i
  have big : 1≤X^2 := Nat.pow_pos xp
  have r : R*(X^2-1)+1=(X^2)^(9*X.factorization p+k) := by
    rw [show R*(X^2-1)=(X^2)^(9*X.factorization p+k)-1 from geom_sum_mul_of_one_le big _]
    exact Nat.sub_add_cancel (Nat.pow_pos (Nat.pow_pos xp))
  have q : s*(X^2-1)+2=2*V := by rw [Nat.mul_sub,mul_one];omega
  have a : s*(X^2-1)+2≡0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr
    (by rw [q];exact dvd_mul_of_dvd_right dvd 2)
  have b : 2*R*(X^2-1)+2≡0 [MOD m] := by
    rw [mul_assoc,show 2*(R*(X^2-1))+2=2*(R*(X^2-1)+1) by rw [mul_add,mul_one],r]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right
      (pow_dvd_pow_of_dvd (dx.trans (dvd_pow_self _ (by decide : 2≠0))) _) _)
  have cop : m.Coprime (X^2-1) := by
    have c : X.Coprime (X^2-1) :=
      ((Nat.coprime_self_sub_right big).mpr (Nat.coprime_one_right _)).of_dvd_left
        (dvd_pow_self X (by decide))
    exact (c.of_dvd_left dx).pow_left _
  have h := Nat.ModEq.cancel_right_of_coprime cop.gcd_eq_one
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (a.trans b.symm))
  exact (Nat.mod_eq_of_lt small).symm.trans h

#print axioms recover
end Concentration
end ErdosWoods.Three.Benelux
