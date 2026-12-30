import Three.BeneluxEndsCube4

/-! # The interval 9*X≤s and s≤27*X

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
    d^12*(132692485202399850496+36954940283207491584*Z+3145308448934223872*Z^2
        +196027837800865792*Z^3+806842836369408*Z^4-1558205493248*Z^5-112633870336*Z^6
        +519462912*Z^7+278528*Z^8+69632*Z^9)
    +n^1*d^11*(-51265685198777016320+312226681521997426688*Z+79117834164604678144*Z^2
        +6009397719327404032*Z^3+338138923022688256*Z^4+984315893284864*Z^5-5003109720064*Z^6
        -70600341504*Z^7+446611456*Z^8)
    +n^2*d^10*(5169791062045605888-240729819179464086528*Z+244301515143577057280*Z^2
        +58966232333756265472*Z^3+3788540809488942080*Z^4+193986615990183936*Z^5
        +296172820187136*Z^6-2365236603392*Z^7+512*Z^8)
    +n^3*d^9*(1608585445081055232+55008219334044685312*Z-287595211257603917824*Z^2
        +67838935579136471040*Z^3+17115737588434020352*Z^4+789869380493740032*Z^5
        +36963514515107840*Z^6-2224128*Z^7)
    +n^4*d^8*(352467689678590848+1161155179376307200*Z+114134007628352613760*Z^2
        -115182241436702720768*Z^3+2956443913268188672*Z^4+1351785026133330688*Z^5-53804705536*Z^6)
    +n^5*d^7*(48489491484064768+11611220009031552*Z-12053659574142550784*Z^2
        +61330440042164506240*Z^3-10555023563255695616*Z^4-647829256490240*Z^5+160512*Z^6)
    +n^6*d^6*(4797800399044608-54410116051887136*Z-17401685296277536*Z^2-12819897237521134240*Z^3
        +4529326305207697696*Z^4-404787776*Z^5)
    +n^7*d^5*(583489180344576-9034096605639168*Z-7622333846345024*Z^2+1105798456746779136*Z^3
        +26748661440*Z^4+1408*Z^5)
    +n^8*d^4*(48427558483648-247254078180912*Z+5309737508903184*Z^2+1315283066276208*Z^3+439536*Z^4)
    +n^9*d^3*(2533214107264-61953635081856*Z+1233664444176768*Z^2-1128788352*Z^3)
    +n^10*d^2*(82644509248-6236532328128*Z-5336760310080*Z^2-576*Z^3)
    +n^11*d^1*(3286867968-278431744000*Z-1466368*Z^2)
    +n^12*(67108864-67108864*Z)

private theorem bounds {X u v : ℤ} (hi : 65536≤X) (hu : 0≤u) (hv : 0≤v) :
    let n := 9*X*u+27*X*v
    let d := 1*u+1*v
    0 ≤ P (X^2) n d - d^12 ∧
    0 ≤ d^6*(4*d^2+4*n*X^2*d+n^2*X^2*(X^2-1))^3 - P (X^2) n d - d^12 := by
  dsimp only
  unfold P
  ring_nf
  obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le hi
  constructor <;> ring_nf <;> positivity

theorem zone4_range {X s : ℤ} (hi : 65536≤X) (lo : 9*X≤s) (cap : s≤27*X) :
    0 < zone4 (X^2) s ∧ zone4 (X^2) s < Q (X^2) s ^ 3 := by
  let u := 27*X-1*s
  let v := 1*s-9*X
  let d := 1*u+1*v
  have pd : 0<d := by unfold d u v;nlinarith
  have e : 9*X*u+27*X*v = s*d := by unfold d u v;ring
  have h := bounds hi (show 0≤u by unfold u;omega) (show 0≤v by unfold v;omega)
  dsimp only at h
  rw [e] at h
  change 0 ≤ P (X^2) (s*d) d - d^12 ∧
    0 ≤ d^6*(4*d^2+4*(s*d)*X^2*d+(s*d)^2*X^2*(X^2-1))^3 - P (X^2) (s*d) d - d^12 at h
  have f : P (X^2) (s*d) d = d^12*zone4 (X^2) s := by unfold P zone4;ring
  have g : d^6*(4*d^2+4*(s*d)*X^2*d+(s*d)^2*X^2*(X^2-1))^3 = d^12*Q (X^2) s ^ 3 := by
    unfold Q
    ring
  rw [f,g] at h
  have pos : 0<d^12 := by positivity
  constructor
  · apply lt_of_mul_lt_mul_left _ pos.le
    rw [mul_zero]
    exact pos.trans_le (sub_nonneg.mp h.1)
  · apply lt_of_mul_lt_mul_left _ pos.le
    exact sub_pos.mp (pos.trans_le (sub_nonneg.mp h.2))

#print axioms zone4_range
end ErdosWoods.Three.Benelux.Dividing.Ends.Cube
