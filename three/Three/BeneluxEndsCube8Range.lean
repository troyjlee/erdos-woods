import Three.BeneluxEndsCube8

/-! # The interval X^2≤100*s and 25*s≤X^2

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
    d^10*(116856337837658267648+103930848572157481984*Z+29101014160375570432*Z^2
        +2458866210030918144*Z^3+34736936946184192*Z^4-1865859079184384*Z^5-24889512241152*Z^6
        +343989706752*Z^7+7657439232*Z^8-179613696*Z^9+2498560*Z^10)
    +n^1*d^9*(-129144063047366910464+185637390893319274496*Z+213959376629458384896*Z^2
        +57842467428345675776*Z^3+4354393672776537088*Z^4+38611901982117888*Z^5
        -2443624656796672*Z^6-16147627247616*Z^7+320227835904*Z^8+78331904*Z^9)
    +n^2*d^8*(6315580370596950144-426186826881052718208*Z-56446524651685681664*Z^2
        +125946088325233453568*Z^3+37825170394406825728*Z^4+2531380502260184832*Z^5
        +10562631159173120*Z^6-790220615388672*Z^7-1807090176*Z^8)
    +n^3*d^7*(301224310404840448+121154966716860865024*Z-387167420394365429760*Z^2
        -194500479738235032576*Z^3+7093980074488036352*Z^4+8137530882077828864*Z^5
        +483395046529648896*Z^6+1774548312832*Z^7+1280*Z^8)
    +n^4*d^6*(12752657452129664-3364011152026700608*Z+218526318783138931072*Z^2
        -63707044088939915648*Z^3-72229480111666364288*Z^4-8318880882696942624*Z^5
        -238750947308352*Z^6+56480*Z^7)
    +n^5*d^5*(5650780126490432-183555378369077248*Z-35062712790731807008*Z^2
        +94719311918238674752*Z^3+29940670857432314400*Z^4-40292065746353664*Z^5+1096320*Z^6)
    +n^6*d^4*(1023211898383744+5816309039362336*Z+466242112109248936*Z^2-29498532936764798264*Z^3
        -3478950419110402440*Z^4+1121848952*Z^5)
    +n^7*d^3*(95384571387136+427718262667696*Z+43539819360424112*Z^2+3178700295744132496*Z^3
        +10884023056*Z^4)
    +n^8*d^2*(4411133916544-90566527256272*Z+1261077318315376*Z^2+43419886480*Z^3+80*Z^4)
    +n^9*d^1*(51616281728-14422905216384*Z+3853249568128*Z^2+2944*Z^3)
    +n^10*(989859840-756904108032*Z+4096*Z^2)

private theorem bounds {X u v : ℤ} (hi : 65536≤X) (hu : 0≤u) (hv : 0≤v) :
    let n := X^2*u+X^2*v
    let d := 100*u+25*v
    0 ≤ P (X^2) n d - d^10 ∧
    0 ≤ d^4*(4*d^2+4*n*X^2*d+n^2*X^2*(X^2-1))^3 - P (X^2) n d - d^10 := by
  dsimp only
  unfold P
  ring_nf
  obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le hi
  constructor <;> ring_nf <;> positivity

theorem zone8_range {X s : ℤ} (hi : 65536≤X) (lo : X^2≤100*s) (cap : 25*s≤X^2) :
    0 < zone8 (X^2) s ∧ zone8 (X^2) s < Q (X^2) s ^ 3 := by
  let u := X^2-25*s
  let v := 100*s-X^2
  let d := 100*u+25*v
  have pd : 0<d := by unfold d u v;nlinarith
  have e : X^2*u+X^2*v = s*d := by unfold d u v;ring
  have h := bounds hi (show 0≤u by unfold u;omega) (show 0≤v by unfold v;omega)
  dsimp only at h
  rw [e] at h
  change 0 ≤ P (X^2) (s*d) d - d^10 ∧
    0 ≤ d^4*(4*d^2+4*(s*d)*X^2*d+(s*d)^2*X^2*(X^2-1))^3 - P (X^2) (s*d) d - d^10 at h
  have f : P (X^2) (s*d) d = d^10*zone8 (X^2) s := by unfold P zone8;ring
  have g : d^4*(4*d^2+4*(s*d)*X^2*d+(s*d)^2*X^2*(X^2-1))^3 = d^10*Q (X^2) s ^ 3 := by
    unfold Q
    ring
  rw [f,g] at h
  have pos : 0<d^10 := by positivity
  constructor
  · apply lt_of_mul_lt_mul_left _ pos.le
    rw [mul_zero]
    exact pos.trans_le (sub_nonneg.mp h.1)
  · apply lt_of_mul_lt_mul_left _ pos.le
    exact sub_pos.mp (pos.trans_le (sub_nonneg.mp h.2))

#print axioms zone8_range
end ErdosWoods.Three.Benelux.Dividing.Ends.Cube
