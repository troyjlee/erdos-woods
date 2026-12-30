import Three.BeneluxEndsCube3

/-! # The interval 3*X≤s and s≤9*X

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
    d^14*(-353115002760324578817024-107433946713884600433664*Z-7921523047343879220224*Z^2
        -82553882749472878592*Z^3+4073625183986487296*Z^4+40423943930642432*Z^5
        -560124736667648*Z^6-4737681031168*Z^7+54302834688*Z^8)
    +n^1*d^13*(363559615342421164221440-697546922369727367022592*Z-210406479478475442337792*Z^2
        -13815557457892133738496*Z^3-89956283343654363136*Z^4+5180485833786843136*Z^5
        +24879596435324928*Z^6-428616824537088*Z^7+344064*Z^8)
    +n^2*d^12*(-79751169435114520094976+1148245545301724377596672*Z-358242359626375012341760*Z^2
        -135670373109259378332672*Z^3-7928859028540020451840*Z^4-24081042365942554624*Z^5
        +1625398920375931904*Z^6-52520542208*Z^7)
    +n^3*d^11*(-5853306382745329692672-512215711118768956371968*Z+1051144327987502058623488*Z^2
        +26997035434517233429504*Z^3-28850234705657004996608*Z^4-1498115241866284080640*Z^5
        -1280038855737344*Z^6-31744*Z^7)
    +n^4*d^10*(421672897105114228736+45152431274382227363968*Z-741037642184712947601216*Z^2
        +272417226005269972934720*Z^3+40084459173754825271168*Z^4-22638631270291243328*Z^5
        +11222854720*Z^6)
    +n^5*d^9*(241410902955891335680+6122050887959063849472*Z+177495175428349943048896*Z^2
        -294608764775703687307136*Z^3-15504919024522127566144*Z^4+165122454565376*Z^5-6144*Z^6)
    +n^6*d^8*(31884763268367846080+484460701691391222400*Z-5109088949982902872272*Z^2
        +116694668854829297824560*Z^3+364489242181976912*Z^4-509557488*Z^5)
    +n^7*d^7*(-280315998092406016-58285947604552324032*Z-1033438105754970029440*Z^2
        -17065098227850750110400*Z^3+10780258960896*Z^4+768*Z^5)
    +n^8*d^6*(-398220536644152320-21520974390690661424*Z-177936208638956129136*Z^2
        +54010129011661680*Z^3+286768*Z^4)
    +n^9*d^5*(-52677978821477760-1965612884243657088*Z-16444824704623725696*Z^2+30168335232*Z^3)
    +n^10*d^4*(-2781349622670976-126532499144182912*Z-168476865442688*Z^2+75392*Z^3)
    +n^11*d^3*(111897104973824-4302666517905408*Z+372342784*Z^2)
    +n^12*d^2*(29029096751104-9512765358080*Z)
    +n^13*d^1*(2199023255552)
    +n^14*(68719476736)

private theorem bounds {X u v : ℤ} (hi : 65536≤X) (hu : 0≤u) (hv : 0≤v) :
    let n := 3*X*u+9*X*v
    let d := 1*u+1*v
    0 ≤ P (X^2) n d - d^14 ∧
    0 ≤ d^8*(4*d^2+4*n*X^2*d+n^2*X^2*(X^2-1))^3 - P (X^2) n d - d^14 := by
  dsimp only
  unfold P
  ring_nf
  obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le hi
  constructor <;> ring_nf <;> positivity

theorem zone3_range {X s : ℤ} (hi : 65536≤X) (lo : 3*X≤s) (cap : s≤9*X) :
    0 < zone3 (X^2) s ∧ zone3 (X^2) s < Q (X^2) s ^ 3 := by
  let u := 9*X-1*s
  let v := 1*s-3*X
  let d := 1*u+1*v
  have pd : 0<d := by unfold d u v;nlinarith
  have e : 3*X*u+9*X*v = s*d := by unfold d u v;ring
  have h := bounds hi (show 0≤u by unfold u;omega) (show 0≤v by unfold v;omega)
  dsimp only at h
  rw [e] at h
  change 0 ≤ P (X^2) (s*d) d - d^14 ∧
    0 ≤ d^8*(4*d^2+4*(s*d)*X^2*d+(s*d)^2*X^2*(X^2-1))^3 - P (X^2) (s*d) d - d^14 at h
  have f : P (X^2) (s*d) d = d^14*zone3 (X^2) s := by unfold P zone3;ring
  have g : d^8*(4*d^2+4*(s*d)*X^2*d+(s*d)^2*X^2*(X^2-1))^3 = d^14*Q (X^2) s ^ 3 := by
    unfold Q
    ring
  rw [f,g] at h
  have pos : 0<d^14 := by positivity
  constructor
  · apply lt_of_mul_lt_mul_left _ pos.le
    rw [mul_zero]
    exact pos.trans_le (sub_nonneg.mp h.1)
  · apply lt_of_mul_lt_mul_left _ pos.le
    exact sub_pos.mp (pos.trans_le (sub_nonneg.mp h.2))

#print axioms zone3_range
end ErdosWoods.Three.Benelux.Dividing.Ends.Cube
