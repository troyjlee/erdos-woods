import Three.BeneluxEndsCube9

/-! # The interval X^2≤25*s and s≤X^2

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
    d^10*(29938639604316489728+28186777828669310976*Z+7613697875350026240*Z^2
        +575264675450759168*Z^3+7130673570201600*Z^4-614808236072960*Z^5+19113299941376*Z^6
        +452053053440*Z^7-6959972352*Z^8-84090880*Z^9+1073152*Z^10)
    +n^1*d^9*(-36674300006246576128+43834994160561541120*Z+57482402378523688960*Z^2
        +14997682889806798848*Z^3+1006001142145925120*Z^4+7164032163602432*Z^5
        -733421069450240*Z^6+28204634101760*Z^7+289238478848*Z^8-5765017600*Z^9)
    +n^2*d^8*(1903022093763965952-118162360486201237504*Z-24513206737129435136*Z^2
        +33308759158713670656*Z^3+9734570252702381056*Z^4+576010415389576192*Z^5
        +1689234211966976*Z^6-214638312024576*Z^7+9928976400896*Z^8-1024*Z^9)
    +n^3*d^7*(37723098954825728+34682656681532362752*Z-104609693988085452800*Z^2
        -58458358102872504832*Z^3+1585538884777034240*Z^4+2088251367307537408*Z^5
        +108148432896914432*Z^6-18324981454080*Z^7+8448*Z^8)
    +n^4*d^6*(-14772543787496064-1213138742957084672*Z+61360695455023348736*Z^2
        -14982332534397004160*Z^3-21003455876397964800*Z^4-2270299234330689024*Z^5
        +4634720117275008*Z^6-686464*Z^7)
    +n^5*d^5*(-1679954370116032-84999531742877440*Z-10346090308937489600*Z^2
        +25972816707666069376*Z^3+9024051031708378240*Z^4-101343147284514304*Z^5+2492288*Z^6)
    +n^6*d^4*(-42398143860096+1016170108751840*Z+146710119870777760*Z^2-8475146358584187744*Z^3
        -1221565805049881120*Z^4+901165440*Z^5)
    +n^7*d^3*(3848022481984+611525909640752*Z+16435512388363248*Z^2+935034948193215632*Z^3+420685072*Z^4)
    +n^8*d^2*(444472697856+35718427997184*Z+795678598016000*Z^2+318094336*Z^3)
    +n^9*d^1*(16578977792+1082526908416*Z-869326848*Z^2)
    +n^10*(318767104-318767104*Z)

private theorem bounds {X u v : ℤ} (hi : 65536≤X) (hu : 0≤u) (hv : 0≤v) :
    let n := X^2*u+X^2*v
    let d := 25*u+1*v
    0 ≤ P (X^2) n d - d^10 ∧
    0 ≤ d^4*(4*d^2+4*n*X^2*d+n^2*X^2*(X^2-1))^3 - P (X^2) n d - d^10 := by
  dsimp only
  unfold P
  ring_nf
  obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le hi
  constructor <;> ring_nf <;> positivity

theorem zone9_range {X s : ℤ} (hi : 65536≤X) (lo : X^2≤25*s) (cap : s≤X^2) :
    0 < zone9 (X^2) s ∧ zone9 (X^2) s < Q (X^2) s ^ 3 := by
  let u := X^2-1*s
  let v := 25*s-X^2
  let d := 25*u+1*v
  have pd : 0<d := by unfold d u v;nlinarith
  have e : X^2*u+X^2*v = s*d := by unfold d u v;ring
  have h := bounds hi (show 0≤u by unfold u;omega) (show 0≤v by unfold v;omega)
  dsimp only at h
  rw [e] at h
  change 0 ≤ P (X^2) (s*d) d - d^10 ∧
    0 ≤ d^4*(4*d^2+4*(s*d)*X^2*d+(s*d)^2*X^2*(X^2-1))^3 - P (X^2) (s*d) d - d^10 at h
  have f : P (X^2) (s*d) d = d^10*zone9 (X^2) s := by unfold P zone9;ring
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

#print axioms zone9_range
end ErdosWoods.Three.Benelux.Dividing.Ends.Cube
