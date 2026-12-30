import Three.BeneluxNineTable
import Three.BeneluxNineZero

/-! # The third remainder forces s below the square of the second -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Nine

private theorem positive {b c s : ℤ} (bp : 0<b) (cp : 0<c) (lo : 74≤s)
    (eq : (b*s+16)*(b*c+256)=(b+8)^4) : s<b^2 := by
  have sp : 0<s := by omega
  have g : b+256 ≤ b*c+256 := by nlinarith only [bp,show 1≤c by omega]
  have k : 4 ≤ b := by
    by_contra! bad
    have l : 90 ≤ b*s+16 := by nlinarith only [show 1≤b by omega,lo]
    have u := pow_le_pow_left₀ (by omega : 0≤b+8) (by omega : b+8≤11) 4
    nlinarith only [eq,u,l,g,bp,mul_le_mul l (show 256≤b*c+256 by omega)
      (by decide : (0:ℤ)≤256) (by omega)]
  by_contra! bad
  have low : b^3+16≤b*s+16 := by
    linarith only [mul_le_mul_of_nonneg_left bad bp.le]
  have diff : 0<224*b^2-384*b-2032 := by nlinarith only [k]
  linarith only [eq,mul_pos bp diff,mul_le_mul low g (by omega) (by positivity)]

theorem third_positive {X A b s : ℤ} (xp : 0<X) (bp : 0<b) (lo : 74≤s)
    (h : (A+8)*s-b-24=X^2*8) (bal : b*(X^2-1)=2*(s-4)^2-2*A) :
    s<b^2 ∧ 0<(A+8)*b-16*s+128 := by
  have id : A*(b*s+16)=(4*s-b-16)^2 := by
    linarith only [bal,congrArg (fun u : ℤ => b*u) h]
  let c := b*A-16*s+8*(b+16)
  have eq : (b*s+16)*(b*c+256)=(b+8)^4 := by
    unfold c
    linarith only [congrArg (fun u : ℤ => b^2*u) id]
  rcases lt_trichotomy c 0 with neg|z|pos
  · have bp' : 0<b*s+16 := by nlinarith only [lo,bp]
    have p : 0<b*c+256 :=
      pos_of_mul_pos_right (eq ▸ (by positivity : 0<(b+8)^4)) bp'.le
    exfalso
    apply negative (d:=-c) bp (by omega) lo _ _ _ h
    · linarith only [p]
    · linarith only [eq]
    · unfold c;ring
  · exfalso
    apply zero xp bp _ _ h
    · simpa only [z,mul_zero,zero_add] using eq
    · unfold c at z;linarith only [z]
  exact ⟨positive bp pos lo eq,by unfold c at pos;linarith only [pos]⟩

theorem second_bound {X A b s : ℤ} (xp : 0<X) (bp : 0<b) (lo : 74≤s)
    (h : (A+8)*s-b-24=X^2*8) (bal : b*(X^2-1)=2*(s-4)^2-2*A) :
    s<b^2 := by
  exact (third_positive xp bp lo h bal).1

#print axioms second_bound
end ErdosWoods.Three.Benelux.Dividing.Nine
