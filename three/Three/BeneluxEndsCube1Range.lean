import Three.BeneluxEndsCube1

/-! # The interval X≤4*s and s≤X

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
    d^14*(-62381349744845524992-14686724524420206592*Z-942688400882601984*Z^2
        -7243652331307008*Z^3-92118692020224*Z^4+906341457920*Z^5-28020211712*Z^6-45252608*Z^7
        +32768*Z^8)
    +n^1*d^13*(46771840439108083712-128471034101017899008*Z-28582561332914946048*Z^2
        -1636538885064216576*Z^3-8800255384580096*Z^4-82199986651136*Z^5+515754008576*Z^6
        -17083334656*Z^7)
    +n^2*d^12*(-8545967854363126784+164277257263623003136*Z-78342821300348223488*Z^2
        -18471679613298548736*Z^3-939964476873635840*Z^4-2638580940963840*Z^5
        -17251402889216*Z^6+419840*Z^7)
    +n^3*d^11*(-3676238063689467904-62014646745619755008*Z+159659994502309789696*Z^2
        -8293830139529689088*Z^3-4050589710485239808*Z^4-178320827226671104*Z^5-37351422976*Z^6)
    +n^4*d^10*(192003385058563584-2583952617272688640*Z-98068401260951297280*Z^2
        +45767183285089334016*Z^3+3529907469892329472*Z^4-51567809660263168*Z^5+2407168*Z^6)
    +n^5*d^9*(381873732847568384+3775563238431032320*Z+15118506408539691520*Z^2
        -40926087763158777600*Z^3-737041760909896192*Z^4+3077748781056*Z^5+256*Z^6)
    +n^6*d^8*(148643624269305728+1001776284560925568*Z+4340441983359524800*Z^2
        +13548014301621196096*Z^3-41569097723743552*Z^4+171817280*Z^5)
    +n^7*d^7*(32417168833478592+162025513659989632*Z+1009683683321152*Z^2+38810554314191488*Z^3
        +7738793468288*Z^4+2176*Z^5)
    +n^8*d^6*(4511814063990784-692050772564384*Z-60733226940185824*Z^2-340528073655975264*Z^3+159693792*Z^4)
    +n^9*d^5*(475615489227520-5390667194446576*Z-24336282704709424*Z^2+598940364592*Z^3+4080*Z^4)
    +n^10*d^4*(29052679100096-954541122449728*Z-3267978611319232*Z^2-174539712*Z^3)
    +n^11*d^3*(-107675404352-132163035686720*Z+5714802157376*Z^2+2112*Z^3)
    +n^12*d^2*(-143554891776-12130110464000*Z+125218816*Z^2)
    +n^13*d^1*(-6140456960-543078490112*Z+4096*Z^2)
    +n^14*(-134217728+134217728*Z)

private theorem bounds {X u v : ℤ} (hi : 65536≤X) (hu : 0≤u) (hv : 0≤v) :
    let n := X*u+X*v
    let d := 4*u+1*v
    0 ≤ P (X^2) n d - d^14 ∧
    0 ≤ d^8*(4*d^2+4*n*X^2*d+n^2*X^2*(X^2-1))^3 - P (X^2) n d - d^14 := by
  dsimp only
  unfold P
  ring_nf
  obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le hi
  constructor <;> ring_nf <;> positivity

theorem zone1_range {X s : ℤ} (hi : 65536≤X) (lo : X≤4*s) (cap : s≤X) :
    0 < zone1 (X^2) s ∧ zone1 (X^2) s < Q (X^2) s ^ 3 := by
  let u := X-1*s
  let v := 4*s-X
  let d := 4*u+1*v
  have pd : 0<d := by unfold d u v;nlinarith
  have e : X*u+X*v = s*d := by unfold d u v;ring
  have h := bounds hi (show 0≤u by unfold u;omega) (show 0≤v by unfold v;omega)
  dsimp only at h
  rw [e] at h
  change 0 ≤ P (X^2) (s*d) d - d^14 ∧
    0 ≤ d^8*(4*d^2+4*(s*d)*X^2*d+(s*d)^2*X^2*(X^2-1))^3 - P (X^2) (s*d) d - d^14 at h
  have f : P (X^2) (s*d) d = d^14*zone1 (X^2) s := by unfold P zone1;ring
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

#print axioms zone1_range
end ErdosWoods.Three.Benelux.Dividing.Ends.Cube
