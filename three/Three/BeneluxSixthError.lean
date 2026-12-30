import Three.BeneluxSixthOffset
import Three.BeneluxSixthBelow
import Three.BeneluxSixthWide
import Three.BeneluxSixthNarrow

/-! # The sixth-degree quotient test without a factor A in the error -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Sixth

theorem no_error {A z k : ℤ} (ap : 129≤A) (res : A%8=1)
    (lim : |k|≤580*A^6) (sharp : 16385≤A → |k|≤72*A^6)
    (dvd : k∣A^12) (eq : z^2=A^12+16*A^11-8*k) : False := by
  obtain ⟨u,lo,hi,tight,pos,sq⟩ := offset_bounds ap res lim sharp eq
  obtain ⟨par,h,hp,odd,ha,hu,mod,b⟩ := gcd_reduction ap res dvd sq
  by_cases sm : A<16385
  · exact below ap res sm lo hi par hp ha mod b pos dvd sq
  have al : 16385≤A := by omega
  obtain ⟨l,r⟩ := tight al
  by_cases big : A<8*h
  · apply wide l r al res odd big hu mod
    rw [sq,sub_sub_cancel]
    exact mul_dvd_mul_left _ dvd
  apply narrow al res l r (by omega) _ dvd sq
  linarith only [b,pow_le_pow_left₀ (show 0≤8*h by omega) (le_of_not_gt big) 6]

#print axioms no_error
end ErdosWoods.Three.Benelux.Dividing.Nine.Sixth
