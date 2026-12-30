import Three.BeneluxEndsCube7

/-! # The interval X^2≤300*s and 100*s≤X^2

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
    d^12*(-59314956684789782863872-36006969858051289207808*Z-7369997163639778852864*Z^2
        -595288048881614561792*Z^3-6456882743015563264*Z^4+183021180102946816*Z^5
        +2958080468849664*Z^6-45882078609408*Z^7-420646600704*Z^8+5011791872*Z^9)
    +n^1*d^11*(20655999721311581488640-131035728924513795009536*Z-77084806215320506250240*Z^2
        -14573690297156229154816*Z^3-1048411160181891789824*Z^4-7455229759519719424*Z^5
        +251988230288281600*Z^6+1845623539233792*Z^7-35517835132928*Z^8-749568*Z^9)
    +n^2*d^10*(151355127250440599936+104126021674540114834048*Z-70108042519602999472640*Z^2
        -52304893454083238406144*Z^3-9484569076323963923712*Z^4-608811081077250866944*Z^5
        -2122523635679214592*Z^6+84183119819579136*Z^7+4310272*Z^8)
    +n^3*d^9*(-246118595129138127616-15862546251247156574464*Z+121334541501288505660416*Z^2
        +13014562995947205623296*Z^3-9991277634496011405312*Z^4-2033770880641375120128*Z^5
        -116481487297039355136*Z^6+16365952000*Z^7)
    +n^4*d^8*(-59969010528460344256-1019828933204446735168*Z-42566010215884865082048*Z^2
        +36213091223997272999808*Z^3+12611009234526904095744*Z^4+839700489697045549472*Z^5
        -26654346800192*Z^6+9440*Z^7)
    +n^5*d^7*(-5121616374650493440-35163010806892826816*Z+2878040316581678956320*Z^2
        -23269023283668921414848*Z^3-3170595712134226000288*Z^4+15389065255603648*Z^5+3023936*Z^6)
    +n^6*d^6*(518705695627283200+20943093669654118256*Z+206822827551193933000*Z^2
        +4556715875250086156872*Z^3+2202075454676558424*Z^4-507911128*Z^5)
    +n^7*d^5*(181552437061046336+4941703058250423744*Z+32170055316273702832*Z^2
        -156749822193844250000*Z^3-57663909936*Z^4+16*Z^5)
    +n^8*d^4*(26560856697638080+471678898800838240*Z+2566197173755531104*Z^2+7597408508704*Z^3+608*Z^4)
    +n^9*d^3*(2452105935736512+31394833686832064*Z-132042611110848*Z^2-114368*Z^3)
    +n^10*d^2*(151280393240576+1073108279394304*Z+1687552*Z^2)
    +n^11*d^1*(6387472007168+3439329280*Z)
    +n^12*(137438953472)

private theorem bounds {X u v : ℤ} (hi : 65536≤X) (hu : 0≤u) (hv : 0≤v) :
    let n := X^2*u+X^2*v
    let d := 300*u+100*v
    0 ≤ P (X^2) n d - d^12 ∧
    0 ≤ d^6*(4*d^2+4*n*X^2*d+n^2*X^2*(X^2-1))^3 - P (X^2) n d - d^12 := by
  dsimp only
  unfold P
  ring_nf
  obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le hi
  constructor <;> ring_nf <;> positivity

theorem zone7_range {X s : ℤ} (hi : 65536≤X) (lo : X^2≤300*s) (cap : 100*s≤X^2) :
    0 < zone7 (X^2) s ∧ zone7 (X^2) s < Q (X^2) s ^ 3 := by
  let u := X^2-100*s
  let v := 300*s-X^2
  let d := 300*u+100*v
  have pd : 0<d := by unfold d u v;nlinarith
  have e : X^2*u+X^2*v = s*d := by unfold d u v;ring
  have h := bounds hi (show 0≤u by unfold u;omega) (show 0≤v by unfold v;omega)
  dsimp only at h
  rw [e] at h
  change 0 ≤ P (X^2) (s*d) d - d^12 ∧
    0 ≤ d^6*(4*d^2+4*(s*d)*X^2*d+(s*d)^2*X^2*(X^2-1))^3 - P (X^2) (s*d) d - d^12 at h
  have f : P (X^2) (s*d) d = d^12*zone7 (X^2) s := by unfold P zone7;ring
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

#print axioms zone7_range
end ErdosWoods.Three.Benelux.Dividing.Ends.Cube
