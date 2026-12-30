import Three.BeneluxLastSize
import Three.BeneluxFourthPair

/-! # The height comparison for the two types of endpoint divisors -/

set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 6000
namespace ErdosWoods.Three.Benelux.Dividing.Nine

private theorem polynomials {A : ℤ} (ap : 129≤A) :
    2^56*(A+8)^2*(A-25)^15 < 210^4*A^20 ∧
    2^39*(A+8)^2*(A-25)^17 < 210^4*A^20 := by
  let q := A-129
  have qp : 0≤q := by unfold q;omega
  rw [show A=q+129 by unfold q;ring]
  constructor <;> apply sub_pos.mp <;> ring_nf <;> positivity

theorem height_comparison {X V A : ℤ} (ap : 129≤A)
    (ht : 210*A^5<32768*X^2) (low : 4*X^4≤(A+8)*V) :
    (A-25)^15<V^2 ∧ (A-25)^17<2^17*V^2 := by
  have pos : 0<A := by omega
  have hp := pow_le_pow_left₀ (by positivity) ht.le 4
  have lp := pow_le_pow_left₀ (by positivity) low 2
  have key : 210^4*A^20 ≤ 2^56*(A+8)^2*V^2 := by
    linarith only [hp,lp]
  obtain ⟨a,b⟩ := polynomials ap
  constructor
  · apply lt_of_mul_lt_mul_left _ (by positivity : 0≤2^56*(A+8)^2)
    exact a.trans_le key
  apply lt_of_mul_lt_mul_left _ (by positivity : 0≤2^39*(A+8)^2)
  linarith only [b,key]

theorem odd_heights {X V W s t A : ℤ} (high : 1000≤X) (vp : 0<V) (wp : 0<W)
    (lo : 74≤s) (tl : 74≤t) (par : s%2=1) (prod : V*W=(X^2)^4)
    (v : 2*V=2+s*(X^2-1)) (w : 2*W=2+t*(X^2-1))
    (ap : 129≤A) (res : A%8=1) (e : (2*X^2+2-s)^2=A*V) :
    210*A^5<32768*X^2 ∧ (A-25)^15<V^2 ∧ (A-25)^17<2^17*V^2 := by
  obtain ⟨bound,_,u,ul,parity,sm,eq⟩ :=
    odd_orientation high vp wp lo tl par prod v w (by omega) e
  have ht := fourth_height high ul ap res parity sm eq
  exact ⟨ht,height_comparison ap ht bound⟩

#print axioms odd_heights
end ErdosWoods.Three.Benelux.Dividing.Nine
