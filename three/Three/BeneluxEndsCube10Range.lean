import Three.BeneluxEndsCube10

/-! # The interval X^2≤s and s≤500*X^2

Homogenize in s and evaluate at a nonnegative linear combination of
the two boundaries. Shifting X to 65536 + t gives nonnegative
coefficients on both sides, with one unit of slack before homogenizing.
-/

set_option autoImplicit false
set_option maxHeartbeats 85000000
set_option maxRecDepth 6000
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Cube
open Ten (Q)

private def P (Z n d : ℤ) :=
    d^9*(69910680822670403584+57740468764817198080*Z+19649167333545228288*Z^2
        +3671345971881814528*Z^3+346232259450081280*Z^4+5323749430808576*Z^5
        -157505549636608*Z^6-3560431608832*Z^7+46993420288*Z^8+1614213120*Z^9-34961408*Z^10
        +509952*Z^11)
    +n^1*d^8*(-7133809880821271040+177418278384847872000*Z+137546373224873650176*Z^2
        +43263828383859824640*Z^3+7391689656536718336*Z^4+621889169814208512*Z^5
        +6307212552560640*Z^6-228817878109184*Z^7-2391025228800*Z^8+49203818496*Z^9+124465152*Z^10)
    +n^2*d^7*(-544868661456454016-77842557147166952064*Z+123663391719138334208*Z^2
        +106137162221310114816*Z^3+31418597683234375424*Z^4+4898680869543969024*Z^5
        +367461833209942016*Z^6+1844585238124288*Z^7-80460427521024*Z^8-154611456*Z^9)
    +n^3*d^6*(2629540999992832+3194214966689805824*Z-118336314057836844544*Z^2
        +2525563020872224256*Z^3+25649492992286261760*Z^4+7588961631842756352*Z^5
        +1069396625095487744*Z^6+71361116736751616*Z^7+119289856*Z^8)
    +n^4*d^5*(5026582618281152+373758126425952768*Z+23351383564716104640*Z^2
        -49275057279809207360*Z^3-15816378999549084800*Z^4-688290467362807968*Z^5
        +42228398482413888*Z^6+59291040*Z^7)
    +n^5*d^4*(231702406839808+18513420216932800*Z-265437379260181664*Z^2+17729408962520487936*Z^3
        -1226906372553186080*Z^4-803970728288664576*Z^5+35267584*Z^6)
    +n^6*d^3*(1307256096000-1283010750111120*Z-46321832801241208*Z^2-2024733009585613880*Z^3
        +985608609562604312*Z^4+92035624*Z^5)
    +n^7*d^2*(-493713358912-80392677137408*Z-4100256800801664*Z^2+1340959097347072*Z^3+279488*Z^4)
    +n^8*d^1*(-18369225536-2603760465472*Z+355796244032*Z^2+832*Z^3)
    +n^9*(-352321536+352321536*Z)

private theorem bounds {X u v : ℤ} (hi : 65536≤X) (hu : 0≤u) (hv : 0≤v) :
    let n := X^2*u+500*X^2*v
    let d := 1*u+1*v
    0 ≤ P (X^2) n d - d^9 ∧
    0 ≤ d^3*(4*d^2+4*n*X^2*d+n^2*X^2*(X^2-1))^3 - P (X^2) n d - d^9 := by
  dsimp only
  unfold P
  ring_nf
  obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le hi
  constructor <;> ring_nf <;> positivity

theorem zone10_range {X s : ℤ} (hi : 65536≤X) (lo : X^2≤s) (cap : s≤500*X^2) :
    0 < zone10 (X^2) s ∧ zone10 (X^2) s < Q (X^2) s ^ 3 := by
  let u := 500*X^2-1*s
  let v := 1*s-X^2
  let d := 1*u+1*v
  have pd : 0<d := by unfold d u v;nlinarith
  have e : X^2*u+500*X^2*v = s*d := by unfold d u v;ring
  have h := bounds hi (show 0≤u by unfold u;omega) (show 0≤v by unfold v;omega)
  dsimp only at h
  rw [e] at h
  change 0 ≤ P (X^2) (s*d) d - d^9 ∧
    0 ≤ d^3*(4*d^2+4*(s*d)*X^2*d+(s*d)^2*X^2*(X^2-1))^3 - P (X^2) (s*d) d - d^9 at h
  have f : P (X^2) (s*d) d = d^9*zone10 (X^2) s := by unfold P zone10;ring
  have g : d^3*(4*d^2+4*(s*d)*X^2*d+(s*d)^2*X^2*(X^2-1))^3 = d^9*Q (X^2) s ^ 3 := by
    unfold Q
    ring
  rw [f,g] at h
  have pos : 0<d^9 := by positivity
  constructor
  · apply lt_of_mul_lt_mul_left _ pos.le
    rw [mul_zero]
    exact pos.trans_le (sub_nonneg.mp h.1)
  · apply lt_of_mul_lt_mul_left _ pos.le
    exact sub_pos.mp (pos.trans_le (sub_nonneg.mp h.2))

#print axioms zone10_range
end ErdosWoods.Three.Benelux.Dividing.Ends.Cube
