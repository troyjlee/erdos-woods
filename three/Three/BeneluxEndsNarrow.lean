import Three.BeneluxEndsSmall

/-!
# Final cancellation for paired ninth powers

The integer sP−80Z−1120+51H has absolute value less than one.
Its vanishing forces 3.328s < Z < 3.334s, so 266 < P < 267.
-/

set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Ninth

private theorem small {Z s : ℤ} (high : 1000000≤Z) (lo : 300000≤s) (up : s<100*Z) :
    -den Z s<iNum Z s ∧ iNum Z s<den Z s := by
  have b : 1024*s^3 ≤ 102400*s^2*Z := by
    linarith only [mul_le_mul_of_nonneg_left up.le (sq_nonneg s)]
  have h : 0<den Z s+iNum Z s+1024*s^3-102400*s^2*Z ∧
      0<den Z s-iNum Z s := by
    let u := Z-1000000
    let v := s-300000
    have hu : 0≤u := by unfold u;omega
    have hv : 0≤v := by unfold v;omega
    unfold den iNum
    rw [show Z=u+1000000 by unfold u;ring,show s=v+300000 by unfold v;ring]
    constructor <;> ring_nf <;> positivity
  constructor <;> linarith only [h.1,h.2,b]

private theorem narrow {Z s : ℤ} (high : 1000000≤Z) (lo : 300000≤s)
    (e : iNum Z s=0) : 3328*s<1000*Z ∧ 1000*Z<3334*s := by
  have z : 0<Z := by omega
  have t : 0<s := by omega
  have b : iNum Z s < 134466*s*Z^2-447684*s^2*Z ∧
      134463*s*Z^2-447685*s^2*Z-1024*s^3 < iNum Z s := by
    let u := Z-1000000
    let v := s-300000
    have hu : 0≤u := by unfold u;omega
    have hv : 0≤v := by unfold v;omega
    unfold iNum
    rw [show Z=u+1000000 by unfold u;ring,show s=v+300000 by unfold v;ring]
    constructor <;> apply sub_pos.mp <;> ring_nf <;> positivity
  have a : 3328*s<1000*Z := by
    by_contra! bad
    linarith only [e,b.1,mul_le_mul_of_nonneg_left bad (show 0≤s*Z by positivity),
      show 0≤s^2*Z by positivity]
  refine ⟨a,?_⟩
  by_contra! bad
  linarith only [e,b.2,mul_le_mul_of_nonneg_left bad (show 0≤s*Z by positivity),
    mul_le_mul_of_nonneg_left (show 3*s≤Z by omega) (sq_nonneg s),
    show 0≤s^2*Z by positivity]

private theorem between {Z s : ℤ} (high : 1000000≤Z) (lo : 300000≤s)
    (left : 3328*s<1000*Z) (right : 1000*Z<3334*s) :
    266*den Z s<pNum Z s ∧ pNum Z s<267*den Z s := by
  have z : 0<Z := by omega
  have t : 0<s := by omega
  have w : 0<s*Z^2 := by positivity
  have b : 0<pNum Z s-266*den Z s-(80*Z-266*s)*s*Z^2+800*s^2*Z ∧
      0<267*den Z s-pNum Z s-(267*s-80*Z)*s*Z^2+1100*s*Z^2 := by
    let u := Z-1000000
    let v := s-300000
    have hu : 0≤u := by unfold u;omega
    have hv : 0≤v := by unfold v;omega
    unfold den pNum
    rw [show Z=u+1000000 by unfold u;ring,show s=v+300000 by unfold v;ring]
    constructor <;> ring_nf <;> positivity
  constructor
  · linarith only [b.1,mul_lt_mul_of_pos_right left w,
      mul_le_mul_of_nonneg_left high (show 0≤s^2*Z by positivity),show 0≤s^2*Z by positivity]
  linarith only [b.2,mul_lt_mul_of_pos_right right w,mul_le_mul_of_nonneg_right lo w.le,w]

theorem impossible {Z s P K S : ℤ} (high : 1000000≤Z) (lo : 1155≤s)
    (big : s≤300000 → 49000000≤Z)
    (p : P*den Z s=pNum Z s) (h : (10*K-P)*den Z s=hNum Z s)
    (k : S-988+2*s=Z*K) (e : s*(S-1020)-(2+s*Z)*P= -72*Z^2-744*Z-1752) : False := by
  have lower := (floor lo big p h).le
  have upper := cap high p k e
  have q := den_pos high lo
  have c := combine p h
  obtain ⟨l,r⟩ := small high lower upper
  have zero : iNum Z s=0 := by
    rcases lt_trichotomy (s*P-80*Z-1120+51*(10*K-P)) 0 with a|a|a
    · linarith only [l,c,mul_le_mul_of_nonneg_right (Int.le_sub_one_of_lt a) q.le]
    · rw [a,zero_mul] at c
      exact c.symm
    linarith only [r,c,mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt a) q.le]
  obtain ⟨a,b⟩ := narrow high lower zero
  obtain ⟨f,g⟩ := between high lower a b
  rcases le_or_gt P 266 with bad|bad
  · linarith only [f,p,mul_le_mul_of_nonneg_right bad q.le]
  linarith only [g,p,mul_le_mul_of_nonneg_right (show 267≤P by omega) q.le]

theorem no_pair {X s : ℤ} (high : 1000≤X) (lo : 1155≤s) (ev : 2 ∣ s*(X^2-1))
    (big : s≤300000 → 7000≤X) :
    ¬ (2+s*X*(X+1) ∣ 2*(X-1)^8 ∧ 2+s*X*(X-1) ∣ 2*(X+1)^8) := by
  rintro ⟨left,right⟩
  obtain ⟨P,K,S,p,h,k,e⟩ := pair high ev left right
  exact impossible (by nlinarith) lo (fun t => by nlinarith [big t]) p h k e

#print axioms no_pair
end ErdosWoods.Three.Benelux.Dividing.Ends.Ninth
