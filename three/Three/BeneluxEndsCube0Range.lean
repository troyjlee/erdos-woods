import Three.BeneluxEndsCube0

/-! # The interval 1155≤s and 4*s≤X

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
    d^15*(12565137841785733120+15039010402596302848*Z+1200819279314366464*Z^2
        +8202711322095616*Z^3+8882012844032*Z^4+603849162752*Z^5-153419776*Z^6)
    +n^1*d^14*(-28479394268537627648+11723617209955816448*Z+29599603782873691136*Z^2
        +2084208527384424448*Z^3+9594763397230592*Z^4+7450960949248*Z^5+306474450944*Z^6)
    +n^2*d^13*(-56876957747320165376-80991558666111875072*Z-25999278968644954112*Z^2
        +19100303588637476864*Z^3+1197934701648703488*Z^4+2828376717819904*Z^5-85400560640*Z^6)
    +n^3*d^12*(45377207175562676992-82197983497411011840*Z-60223106830052290560*Z^2
        -34461842753251038208*Z^3+4048177890255341056*Z^4+228187908756946944*Z^5+26255360*Z^6)
    +n^4*d^11*(728607178788469760+164739371323979809792*Z-17089867573073577472*Z^2
        +141200261667727616*Z^3-10367609443123299584*Z^4-422246007639552*Z^5+16384*Z^6)
    +n^5*d^10*(1014219566460288256-35296053941895379584*Z+151981567304659196864*Z^2
        +9586306722129588544*Z^3+8259718711396662912*Z^4+113484260800*Z^5+64*Z^6)
    +n^6*d^9*(1144430790093940800+1574177456958207360*Z-76286731880152542592*Z^2
        +39740255745729808000*Z^3+11765334835688768*Z^4+329737216*Z^5)
    +n^7*d^8*(513062681421755904+2298634954150068480*Z+10792735560968479152*Z^2
        -34243535306065621072*Z^3-8660643927664*Z^4-496*Z^5)
    +n^8*d^7*(136973605670727424+638690131439107056*Z+2095486468932405552*Z^2
        +10505159481268519376*Z^3+625453584*Z^4)
    +n^9*d^6*(24714546287596544+70433888719850112*Z+248126527834976640*Z^2+477853767327104*Z^3+45696*Z^4)
    +n^10*d^5*(3269885950401856-4451188801333696*Z-3885148912000064*Z^2+46455908544*Z^3)
    +n^11*d^4*(285317328397312-2471329662871040*Z-4057359690194944*Z^2+1712640*Z^3)
    +n^12*d^3*(12809760591744-501220379008640*Z-929769566592*Z^2+128*Z^3)
    +n^13*d^2*(106544099328-55929098461184*Z+59109376*Z^2)
    +n^14*d^1*(4982833152-2822951141376*Z)
    +n^15*(117440512-117440512*Z)

private theorem bounds {X u v : ℤ} (hi : 65536≤X) (hu : 0≤u) (hv : 0≤v) :
    let n := 1155*u+X*v
    let d := 1*u+4*v
    0 ≤ P (X^2) n d - d^15 ∧
    0 ≤ d^9*(4*d^2+4*n*X^2*d+n^2*X^2*(X^2-1))^3 - P (X^2) n d - d^15 := by
  dsimp only
  unfold P
  ring_nf
  obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le hi
  constructor <;> ring_nf <;> positivity

theorem zone0_range {X s : ℤ} (hi : 65536≤X) (lo : 1155≤s) (cap : 4*s≤X) :
    0 < zone0 (X^2) s ∧ zone0 (X^2) s < Q (X^2) s ^ 3 := by
  let u := X-4*s
  let v := 1*s-1155
  let d := 1*u+4*v
  have pd : 0<d := by unfold d u v;nlinarith
  have e : 1155*u+X*v = s*d := by unfold d u v;ring
  have h := bounds hi (show 0≤u by unfold u;omega) (show 0≤v by unfold v;omega)
  dsimp only at h
  rw [e] at h
  change 0 ≤ P (X^2) (s*d) d - d^15 ∧
    0 ≤ d^9*(4*d^2+4*(s*d)*X^2*d+(s*d)^2*X^2*(X^2-1))^3 - P (X^2) (s*d) d - d^15 at h
  have f : P (X^2) (s*d) d = d^15*zone0 (X^2) s := by unfold P zone0;ring
  have g : d^9*(4*d^2+4*(s*d)*X^2*d+(s*d)^2*X^2*(X^2-1))^3 = d^15*Q (X^2) s ^ 3 := by
    unfold Q
    ring
  rw [f,g] at h
  have pos : 0<d^15 := by positivity
  constructor
  · apply lt_of_mul_lt_mul_left _ pos.le
    rw [mul_zero]
    exact pos.trans_le (sub_nonneg.mp h.1)
  · apply lt_of_mul_lt_mul_left _ pos.le
    exact sub_pos.mp (pos.trans_le (sub_nonneg.mp h.2))

#print axioms zone0_range
end ErdosWoods.Three.Benelux.Dividing.Ends.Cube
