import Three.BeneluxSeventhTight

/-!
# A seventh-degree approximation with a free denominator

Write H for a positive odd integer clearing a possible failure of the
27th-power divisibility. The integral square root z now has leading
term H times the polynomial. Its parity forces a gap of at least two.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace ErdosWoods.Three.Benelux.Dividing.Nine.Mass

def root7 (A : ℤ) : ℤ :=
  A^7+8*A^6-32*A^5+256*A^4-2560*A^3+28672*A^2-344064*A+4325376

private theorem expansion {A : ℤ} (ap : 129≤A) :
    A^7<root7 A ∧
    A^14+16*A^13 < (root7 A)^2 ∧
    (root7 A)^2 < A^14+16*A^13+112459776*A^6 := by
  let t := A-129
  have tp : 0≤t := by unfold t;omega
  unfold root7
  rw [show A=t+129 by unfold t;ring]
  refine ⟨sub_pos.mp ?_,sub_pos.mp ?_,sub_pos.mp ?_⟩ <;> ring_nf <;> positivity

private theorem gap {A H z k : ℤ} (ak : k%2=1)
    (eq : z^2=H^2*(A^14+16*A^13)-8*k) :
    |z|+2≤H*root7 A ∨ H*root7 A+2≤|z| := by
  let p := H*root7 A
  have d : (16:ℤ)∣p^2-H^2*(A^14+16*A^13) := by
    let t := A^6-4*A^5+32*A^4-320*A^3+3584*A^2-43008*A+540672
    have r : root7 A=A^7+8*t := by unfold t root7;ring
    unfold p
    rw [r]
    exact ⟨H^2*(A^7*t+4*t^2-A^13),by ring⟩
  have e : p^2≠|z|^2 := by rw [sq_abs];omega
  have par : p%2=|z|%2 := by
    have g (x : ℤ) : x^2%2=x%2 := by
      rw [sq, Int.mul_emod]
      rcases (show x%2=0 ∨ x%2=1 by omega) with h|h <;> rw [h] <;> decide
    rw [←g p,←g |z|,sq_abs]
    omega
  have ne : p≠|z| := by intro u;exact e (by rw [u])
  change |z|+2≤p ∨ p+2≤|z|
  omega

/-- Either the parameter is small relative to H or the error has
size at least H A⁷ / 16. -/
theorem root_gap {A H z k : ℤ} (ap : 129≤A) (hp : 0<H) (ak : k%2=1)
    (small : |k|≤H^2*A^13) (eq : z^2=H^2*(A^14+16*A^13)-8*k) :
    A<2^25*H ∨ H*A^7 < 16*|k| := by
  obtain ⟨p,l,u⟩ := expansion ap
  have pa : 0<A := by omega
  have zl : H*A^7 ≤ |z| := by
    by_contra! bad
    have h := pow_le_pow_left₀ (abs_nonneg _) bad.le 2
    rw [sq_abs] at h
    linarith only [h,eq,small,le_abs_self k,show 0<H^2*A^13 by positivity]
  have pl := mul_lt_mul_of_pos_left p hp
  have mn : 4*H*A^7 < 112459776*H^2*A^6+8*|k| := by
    rcases gap ak eq with a|a
    · have t := mul_le_mul_of_nonneg_right a
        (show 0≤H*root7 A+|z| by linarith only [pl,abs_nonneg z,show 0<H*A^7 by positivity])
      have r := mul_lt_mul_of_pos_left u (show 0<H^2 by positivity)
      have e := sq_abs z
      linarith only [t,r,e,eq,pl,zl,le_abs_self k]
    have t := mul_le_mul_of_nonneg_right a
      (show 0≤H*root7 A+|z| by linarith only [pl,abs_nonneg z,show 0<H*A^7 by positivity])
    have r := mul_lt_mul_of_pos_left l (show 0<H^2 by positivity)
    linarith only [t,r,sq_abs z,eq,pl,zl,neg_le_abs k,show 0<H^2*A^6 by positivity]
  by_cases b : A<2^25*H
  · exact Or.inl b
  right
  linarith only [mn,mul_le_mul_of_nonneg_right (le_of_not_gt b)
    (show 0≤H*A^6 by positivity),show 0<H^2*A^6 by positivity]

#print axioms root_gap
end ErdosWoods.Three.Benelux.Dividing.Nine.Mass
