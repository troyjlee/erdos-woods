import Three.BeneluxEndsCube5

/-! # The interval 27*X≤s and s≤81*X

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
    d^11*(571036856465937845248+251102154742016345088*Z+26250415615646258176*Z^2
        +1578542294711228416*Z^3+9161676168089600*Z^4+220931619971072*Z^5-10634966478848*Z^6
        +360109629440*Z^7+1120436224*Z^8-12120064*Z^9)
    +n^1*d^10*(-14081687002703419392+1412078713274434907136*Z+552421510930591194112*Z^2
        +50434741256079325184*Z^3+2727537327115362304*Z^4+11831881087586304*Z^5
        +136740930547712*Z^6-5811332050944*Z^7+222773002240*Z^8)
    +n^2*d^9*(26721650491576627456-500161533775692374784*Z+1112667029654042120192*Z^2
        +421728469142356749312*Z^3+32018340873845586432*Z^4+1563159943382694912*Z^5
        +3571358136043520*Z^6+14835288422400*Z^7-27648*Z^8)
    +n^3*d^8*(5390817682297477888+76874989279572356864*Z-765600522748474052096*Z^2
        +278882743618972856320*Z^3+125332613910399636992*Z^4+6733942716736925184*Z^5
        +295502787845780480*Z^6-499671040*Z^7)
    +n^4*d^7*(-351162278907566336-7563007654358214784*Z+206613847807005718464*Z^2
        -303774362519542194112*Z^3-2556683720783633536*Z^4+10235369322121532480*Z^5
        +277187912000*Z^6+128*Z^7)
    +n^5*d^6*(-445421689734675968-5557775894723270528*Z-25055977619769118976*Z^2
        +121546210334675099584*Z^3-9031084401692491584*Z^4+156299158936512*Z^5+515648*Z^6)
    +n^6*d^5*(-102482456890995072-1219283614684340736*Z-3349938761269659056*Z^2
        -27440156241385752944*Z^3-2051007056863144848*Z^4+1633250864*Z^5)
    +n^7*d^4*(-11036809014126848-74041844166982912*Z-58910731399550416*Z^2+248837640346267440*Z^3
        +251489520656*Z^4+144*Z^5)
    +n^8*d^3*(-804366028936832+14178278902373552*Z+111323118776055536*Z^2-49716659022320*Z^3-37680*Z^4)
    +n^9*d^2*(-29139673375872+1974117541952896*Z+18226036695708288*Z^2-31067008*Z^3)
    +n^10*d^1*(41850863616+175781048975360*Z-41766682624*Z^2)
    +n^11*(822095872+7558320332800*Z+12288*Z^2)

private theorem bounds {X u v : ℤ} (hi : 65536≤X) (hu : 0≤u) (hv : 0≤v) :
    let n := 27*X*u+81*X*v
    let d := 1*u+1*v
    0 ≤ P (X^2) n d - d^11 ∧
    0 ≤ d^5*(4*d^2+4*n*X^2*d+n^2*X^2*(X^2-1))^3 - P (X^2) n d - d^11 := by
  dsimp only
  unfold P
  ring_nf
  obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le hi
  constructor <;> ring_nf <;> positivity

theorem zone5_range {X s : ℤ} (hi : 65536≤X) (lo : 27*X≤s) (cap : s≤81*X) :
    0 < zone5 (X^2) s ∧ zone5 (X^2) s < Q (X^2) s ^ 3 := by
  let u := 81*X-1*s
  let v := 1*s-27*X
  let d := 1*u+1*v
  have pd : 0<d := by unfold d u v;nlinarith
  have e : 27*X*u+81*X*v = s*d := by unfold d u v;ring
  have h := bounds hi (show 0≤u by unfold u;omega) (show 0≤v by unfold v;omega)
  dsimp only at h
  rw [e] at h
  change 0 ≤ P (X^2) (s*d) d - d^11 ∧
    0 ≤ d^5*(4*d^2+4*(s*d)*X^2*d+(s*d)^2*X^2*(X^2-1))^3 - P (X^2) (s*d) d - d^11 at h
  have f : P (X^2) (s*d) d = d^11*zone5 (X^2) s := by unfold P zone5;ring
  have g : d^5*(4*d^2+4*(s*d)*X^2*d+(s*d)^2*X^2*(X^2-1))^3 = d^11*Q (X^2) s ^ 3 := by
    unfold Q
    ring
  rw [f,g] at h
  have pos : 0<d^11 := by positivity
  constructor
  · apply lt_of_mul_lt_mul_left _ pos.le
    rw [mul_zero]
    exact pos.trans_le (sub_nonneg.mp h.1)
  · apply lt_of_mul_lt_mul_left _ pos.le
    exact sub_pos.mp (pos.trans_le (sub_nonneg.mp h.2))

#print axioms zone5_range
end ErdosWoods.Three.Benelux.Dividing.Ends.Cube
