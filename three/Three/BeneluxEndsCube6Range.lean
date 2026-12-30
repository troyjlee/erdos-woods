import Three.BeneluxEndsCube6

/-! # The interval 81*X≤s and 300*s≤X^2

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
    d^11*(-11281510470459540904960-5990391132643646688256*Z-1018391781436694258688*Z^2
        -84240378631787250688*Z^3-712636205427052544*Z^4-26580653054066688*Z^5
        -54289110215680*Z^6+2338345189376*Z^7-11932254208*Z^8+164855808*Z^9)
    +n^1*d^10*(5252734653833058971648-25041972277125331769344*Z-12839769662267304224768*Z^2
        -2009695512355522736128*Z^3-149012197710675466240*Z^4-934485561035603968*Z^5
        -28460284011216896*Z^6-15081572314112*Z^7+981290516480*Z^8)
    +n^2*d^9*(-562993951036606143488+22332986500575766778368*Z-14714634520667218741248*Z^2
        -8991253177164554648064*Z^3-1305998987297208582656*Z^4-87504877268972558848*Z^5
        -301890914633241600*Z^6-7358778637964544*Z^7+1643776*Z^8)
    +n^3*d^8*(-58118656475956881920-5779457320706511160832*Z+24465707683305354065408*Z^2
        +588197564228552308736*Z^3-2019502149703326410752*Z^4-280177288947604728832*Z^5
        -17020030022030168576*Z^6+850727936*Z^7)
    +n^4*d^7*(-1880477956245459136+230993067117278029440*Z-11032188731743741701248*Z^2
        +7318207335801858576576*Z^3+1726620871519718125312*Z^4+25745419650630147712*Z^5
        +3863425641152*Z^6+1472*Z^7)
    +n^5*d^6*(517275269361923328+34943253012716152000*Z+1704260161753605898624*Z^2
        -5267659254858258127680*Z^3-415536282816922657280*Z^4+5620195664657920*Z^5+535552*Z^6)
    +n^6*d^5*(59084275784904320+3024467453577385008*Z-18354298427369517840*Z^2
        +1468256739358955149456*Z^3-1079906215006734128*Z^4-465363200*Z^5)
    +n^7*d^4*(735928920266752-59126192117422784*Z-4183742712852271744*Z^2-149416341685668129408*Z^3
        +6631341952*Z^4+64*Z^5)
    +n^8*d^3*(-275127818622400-25863353021962784*Z-603224106027306784*Z^2+48100983882656*Z^3-17568*Z^4)
    +n^9*d^2*(-26913755124736-1567633264047104*Z-29629349826141184*Z^2-531456*Z^3)
    +n^10*d^1*(-945328095232-44061249241088*Z+1024327680*Z^2)
    +n^11*(-18605932544+568361746432*Z)

private theorem bounds {X u v : ℤ} (hi : 65536≤X) (hu : 0≤u) (hv : 0≤v) :
    let n := 81*X*u+X^2*v
    let d := 1*u+300*v
    0 ≤ P (X^2) n d - d^11 ∧
    0 ≤ d^5*(4*d^2+4*n*X^2*d+n^2*X^2*(X^2-1))^3 - P (X^2) n d - d^11 := by
  dsimp only
  unfold P
  ring_nf
  obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le hi
  constructor <;> ring_nf <;> positivity

theorem zone6_range {X s : ℤ} (hi : 65536≤X) (lo : 81*X≤s) (cap : 300*s≤X^2) :
    0 < zone6 (X^2) s ∧ zone6 (X^2) s < Q (X^2) s ^ 3 := by
  let u := X^2-300*s
  let v := 1*s-81*X
  let d := 1*u+300*v
  have pd : 0<d := by unfold d u v;nlinarith
  have e : 81*X*u+X^2*v = s*d := by unfold d u v;ring
  have h := bounds hi (show 0≤u by unfold u;omega) (show 0≤v by unfold v;omega)
  dsimp only at h
  rw [e] at h
  change 0 ≤ P (X^2) (s*d) d - d^11 ∧
    0 ≤ d^5*(4*d^2+4*(s*d)*X^2*d+(s*d)^2*X^2*(X^2-1))^3 - P (X^2) (s*d) d - d^11 at h
  have f : P (X^2) (s*d) d = d^11*zone6 (X^2) s := by unfold P zone6;ring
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

#print axioms zone6_range
end ErdosWoods.Three.Benelux.Dividing.Ends.Cube
