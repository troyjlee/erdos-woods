import Three.BeneluxEndsCube2

/-! # The interval X≤s and s≤3*X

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
    d^14*(27360506728435180405760+6542635573108075506688*Z+303716524206343420928*Z^2
        +1940807343901904896*Z^3-288957000160686080*Z^4-1737935584903168*Z^5
        +31247939371008*Z^6+27771043840*Z^7+179863552*Z^8)
    +n^1*d^13*(-44445033972392545472512+50105808462705002148864*Z+12295121349381197972480*Z^2
        +504908003368091109376*Z^3+1465429888726708224*Z^4-343005329722609664*Z^5
        -952109526007808*Z^6+18527531499520*Z^7)
    +n^2*d^12*(13244423228056603001088-123903759110295163543296*Z+22083661273034105024512*Z^2
        +7615317942191132736512*Z^3+274088459189258682880*Z^4+180625298133602304*Z^5
        -100116919909374976*Z^6+192483328*Z^7)
    +n^3*d^11*(188908181019927964928+71404165212324901042432*Z-104117907925171587713536*Z^2
        -4225401180989978720256*Z^3+1552252575928286745088*Z^4+48624590220937004544*Z^5
        -15402662682624*Z^6+2048*Z^7)
    +n^4*d^10*(-294207142238285419520-10025696701012064622208*Z+91969988947310159327808*Z^2
        -25120471672106962895168*Z^3-3194671386267241702272*Z^4-765720665401252288*Z^5+23836352*Z^6)
    +n^5*d^9*(-66904013709592899328-1087980878035333124992*Z-28355753309156270475648*Z^2
        +33601503866589636864576*Z^3+1440090017970761429952*Z^4-11764738987968*Z^5+448*Z^6)
    +n^6*d^8*(-1620644404861160256+14963686674599791744*Z+1476127668380241602640*Z^2
        -16235453313287270437360*Z^3+393150567816167472*Z^4+597235760*Z^5)
    +n^7*d^7*(2423354115727473920+44676420647110978176*Z+301408267790999561424*Z^2
        +2973704842202469116880*Z^3+2058897564400*Z^4+1264*Z^5)
    +n^8*d^6*(638590563946755072+10317855342581737808*Z+49081517353085747472*Z^2
        +189859510489975280*Z^3+38426544*Z^4)
    +n^9*d^5*(104514311701585408+1163464680973676480*Z+4247482368075925184*Z^2+23415057216*Z^3+64*Z^4)
    +n^10*d^4*(12410883218645120+101889181816512128*Z+7438794079232384*Z^2-2678912*Z^3)
    +n^11*d^3*(1091912094674944+6069125752659968*Z-72764690432*Z^2)
    +n^12*d^2*(70248603283456+181233944961024*Z+749568*Z^2)
    +n^13*d^1*(3082880548864+9495904256*Z)
    +n^14*(68719476736)

private theorem bounds {X u v : ℤ} (hi : 65536≤X) (hu : 0≤u) (hv : 0≤v) :
    let n := X*u+3*X*v
    let d := 1*u+1*v
    0 ≤ P (X^2) n d - d^14 ∧
    0 ≤ d^8*(4*d^2+4*n*X^2*d+n^2*X^2*(X^2-1))^3 - P (X^2) n d - d^14 := by
  dsimp only
  unfold P
  ring_nf
  obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le hi
  constructor <;> ring_nf <;> positivity

theorem zone2_range {X s : ℤ} (hi : 65536≤X) (lo : X≤s) (cap : s≤3*X) :
    0 < zone2 (X^2) s ∧ zone2 (X^2) s < Q (X^2) s ^ 3 := by
  let u := 3*X-1*s
  let v := 1*s-X
  let d := 1*u+1*v
  have pd : 0<d := by unfold d u v;nlinarith
  have e : X*u+3*X*v = s*d := by unfold d u v;ring
  have h := bounds hi (show 0≤u by unfold u;omega) (show 0≤v by unfold v;omega)
  dsimp only at h
  rw [e] at h
  change 0 ≤ P (X^2) (s*d) d - d^14 ∧
    0 ≤ d^8*(4*d^2+4*(s*d)*X^2*d+(s*d)^2*X^2*(X^2-1))^3 - P (X^2) (s*d) d - d^14 at h
  have f : P (X^2) (s*d) d = d^14*zone2 (X^2) s := by unfold P zone2;ring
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

#print axioms zone2_range
end ErdosWoods.Three.Benelux.Dividing.Ends.Cube
