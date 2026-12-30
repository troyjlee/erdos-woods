import Three.BeneluxRegularCycle

/-! # The degree-26 obstruction on the second regular chain

Truncating the square root at its constant term, and clearing the
denominator 2²³, puts the scaled square strictly in a gap shorter than
82000/t. Congruences modulo 16 and 16384 exclude an integral root.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
namespace ErdosWoods.Three.Benelux.Regular
open Vieta

private def P (t : ℤ) : ℤ :=
  t^26-t^25+25*t^24-24*t^23+276*t^22
  -253*t^21+1771*t^20-1540*t^19+7315*t^18-5985*t^17
  +20349*t^16-15504*t^15+38760*t^14-27132*t^13+50388*t^12
  -31824*t^11+43758*t^10-24310*t^9+24310*t^8-11440*t^7
  +8008*t^6-3003*t^5+1365*t^4-364*t^3+91*t^2
  -13*t+1

private def Q (t : ℤ) : ℤ :=
  8388608*t^13-4194304*t^12+103809024*t^11-48758784*t^10+490930176*t^9
  -212303872*t^8+1104994304*t^7-425938944*t^6+1194582784*t^5-387091840*t^4
  +542992800*t^3-129955760*t^2+67720270*t-7435355

private theorem formula (t a : ℕ) (e : a+1=t) :
    ((pair t a 13).2:ℤ) = P t := by
  have c : (t:ℤ)*a-(t:ℤ)^2-1= -t-1 := by subst t;push_cast;ring
  rw [(pair_formula t a 13).1,c]
  unfold P
  simp only [U]
  ring

private theorem gap (t : ℤ) (h : 9≤t) :
    0<Q t ∧ (Q t)^2<8388608^2*P t ∧
      t*(8388608^2*P t-(Q t)^2)<2*82000*Q t := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0≤z ∧ t=z+9 := ⟨t-9,by omega,by omega⟩
  refine ⟨?_,sub_pos.mp ?_,sub_pos.mp ?_⟩
  · unfold Q;ring_nf;positivity
  · unfold P Q;ring_nf;positivity
  unfold P Q;ring_nf;positivity

private theorem small :
    ∀ i : Fin 160, let u : ℤ := 40*(i.val:ℤ)+9; 82000 ≤ u*((-Q u)%16384) := by
  decide +kernel

private theorem mod16 {t : ℤ} (h : t%8=1) : Q t %16=3 := by
  obtain ⟨m,rfl⟩ : ∃ m : ℤ,t=1+8*m := ⟨t/8,by omega⟩
  unfold Q
  ring_nf
  omega

theorem no_thirteen {a t S : ℕ} (e : a+1=t) (rt : t%40=9)
    (p : (pair t a 13).2 = S^2) : False := by
  have g := formula t a e
  rw [p,Nat.cast_pow] at g
  clear p
  obtain ⟨q,l,u⟩ := gap t (by omega)
  rw [←g] at l u
  let D := 8388608*(S:ℤ)-Q t
  have dp : 0<D := by
    unfold D
    by_contra! h
    nlinarith only [l,pow_le_pow_left₀ (by positivity : 0≤8388608*(S:ℤ)) (by omega : 8388608*(S:ℤ)≤Q t) 2]
  have b : (t:ℤ)*D < 82000 := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0≤2*Q t)
    have w := mul_nonneg (by positivity : 0≤(t:ℤ)) (sq_nonneg D)
    dsimp [D] at *
    linarith only [w,u]
  have c : 13≤D := by
    have a := mod16 (t:=(t:ℤ)) (by omega)
    unfold D;omega
  have lim : t<6400 := by
    have h := mul_le_mul_of_nonneg_left c (by positivity : 0≤(t:ℤ))
    omega
  have w := small ⟨t/40,by omega⟩
  dsimp only at w
  rw [show 40*((t/40:ℕ):ℤ)+9=t by omega] at w
  have y : (-Q t)%16384 ≤ D := by
    have : (-Q t)%16384=D%16384 := by unfold D;omega
    rw [this];omega
  exact (not_le.mpr b) (w.trans (mul_le_mul_of_nonneg_left y (by positivity)))

#print axioms no_thirteen
end ErdosWoods.Three.Benelux.Regular
