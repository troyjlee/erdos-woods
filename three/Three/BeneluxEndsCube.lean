import Three.BeneluxEndsCube0Range
import Three.BeneluxEndsCube1Range
import Three.BeneluxEndsCube2Range
import Three.BeneluxEndsCube3Range
import Three.BeneluxEndsCube4Range
import Three.BeneluxEndsCube5Range
import Three.BeneluxEndsCube6Range
import Three.BeneluxEndsCube7Range
import Three.BeneluxEndsCube8Range
import Three.BeneluxEndsCube9Range
import Three.BeneluxEndsCube10Range
import Three.BeneluxEndsCube11Range

/-!
# Simultaneous endpoint eleventh powers force a center below 65536

The boundaries are X/4, X, 3X, 9X, 27X, 81X, X²/300, X²/100,
X²/25, X² and 500X². Each of the twelve intervals supplies
a strictly positive multiple of (4UW)³ below (4UW)³.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Cube

theorem interval {X U W s : ℕ} (lo : 1155≤s) (cp : U.Coprime W)
    (l : 2*U=2+s*(X*(X+1))) (r : 2*W=2+s*(X*(X-1)))
    (a : U∣(X-1)^10) (b : W∣(X+1)^10) : X<65536 := by
  by_contra! high
  have hi : 65536 ≤ (X:ℤ) := by omega
  have px : 1≤X := by omega
  have l' : 2*(U:ℤ)=2+s*(X:ℤ)*(X+1:ℤ) := by
    rw [mul_assoc (s:ℤ)]
    exact_mod_cast l
  have r' : 2*(W:ℤ)=2+s*(X:ℤ)*(X-1:ℤ) := by
    rw [mul_assoc (s:ℤ)]
    zify [px] at r
    exact r
  have a' : (U:ℤ)∣((X:ℤ)-1)^10 := by zify [px] at a;exact a
  have test := @exclude X s U W (by simpa using cp) l' r' a' (by exact_mod_cast b)
  rcases le_or_gt (4*(s:ℤ)) X with h0|h0
  · exact test zone0_cert (zone0_range hi (by omega) h0)
  rcases le_or_gt (s:ℤ) X with h1|h1
  · exact test zone1_cert (zone1_range hi h0.le h1)
  rcases le_or_gt (s:ℤ) (3*(X:ℤ)) with h2|h2
  · exact test zone2_cert (zone2_range hi h1.le h2)
  rcases le_or_gt (s:ℤ) (9*(X:ℤ)) with h3|h3
  · exact test zone3_cert (zone3_range hi h2.le h3)
  rcases le_or_gt (s:ℤ) (27*(X:ℤ)) with h4|h4
  · exact test zone4_cert (zone4_range hi h3.le h4)
  rcases le_or_gt (s:ℤ) (81*(X:ℤ)) with h5|h5
  · exact test zone5_cert (zone5_range hi h4.le h5)
  rcases le_or_gt (300*(s:ℤ)) ((X:ℤ)^2) with h6|h6
  · exact test zone6_cert (zone6_range hi h5.le h6)
  rcases le_or_gt (100*(s:ℤ)) ((X:ℤ)^2) with h7|h7
  · exact test zone7_cert (zone7_range hi h6.le h7)
  rcases le_or_gt (25*(s:ℤ)) ((X:ℤ)^2) with h8|h8
  · exact test zone8_cert (zone8_range hi h7.le h8)
  rcases le_or_gt (s:ℤ) ((X:ℤ)^2) with h9|h9
  · exact test zone9_cert (zone9_range hi h8.le h9)
  rcases le_or_gt (s:ℤ) (500*(X:ℤ)^2) with h10|h10
  · exact test zone10_cert (zone10_range hi h9.le h10)
  exact test zone11_cert (zone11_range hi h10.le)

#print axioms interval
end ErdosWoods.Three.Benelux.Dividing.Ends.Cube
