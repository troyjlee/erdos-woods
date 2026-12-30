import Three.BeneluxEndsCeiling
import Three.BeneluxEndsPolynomials
import Mathlib.Data.Nat.Prime.Int

/-!
# Four endpoint divisibility certificates

At a signed coordinate z put U = 1+s z(z+1)/2 and suppose U ∣ (z−1)⁹.
For each numerator P we exhibit integer polynomials a,b with
P(z²,s) = 4 U a(z,s) + 4 (z−1)⁹ b(z,s). Using both signs gives
divisibility by Q, since the two endpoint quotients are coprime.
-/

set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Ten

private def AtEnd (P : ℤ → ℤ → ℤ) : Prop :=
  ∀ {z s U : ℤ}, 2*U=2+s*z*(z+1) → U∣(z-1)^9 → 4*U∣P (z^2) s

private theorem s_cert : AtEnd sn := by
  rintro z s U h ⟨k,e⟩
  let a := -2008-1528*z^2-520*z^4-40*z^6 +
    s*(2+1004*z-932*z^2+764*z^3-512*z^4+260*z^5-92*z^6+20*z^7-2*z^8)
  let b := z*s^2
  refine ⟨a+k*b,?_⟩
  have i : sn (z^2) s = 2*(2+s*z*(z+1))*a + 4*(z-1)^9*b := by
    unfold sn a b;ring
  rw [i,←h,e]
  ring

private theorem j_cert : AtEnd jn := by
  rintro z s U h ⟨k,e⟩
  let a := 18496+9736*z^2+1504*z^4+4*z^6 +
    s*(-196-9248*z+7472*z^2-4868*z^3+2348*z^4-752*z^5+128*z^6-2*z^7-2*z^8)
  let b := (11+z)*s^2
  refine ⟨a+k*b,?_⟩
  have i : jn (z^2) s = 2*(2+s*z*(z+1))*a + 4*(z-1)^9*b := by
    unfold jn a b;ring
  rw [i,←h,e]
  ring

private theorem h_cert : AtEnd hn := by
  rintro z s U h ⟨k,e⟩
  let a := -42624-11064*z^2-96*z^4+4*z^6 +
    s*(2684+21312*z-13008*z^2+5532*z^3-1332*z^4+48*z^5+48*z^6-2*z^7-2*z^8) +
    s^2*(320-1440*z+3360*z^2-5040*z^3+5040*z^4-3360*z^5+1440*z^6-360*z^7+40*z^8)
  let b := (11+z)*s^2-20*(1+z)*s^3
  refine ⟨a+k*b,?_⟩
  have i : hn (z^2) s = 2*(2+s*z*(z+1))*a + 4*(z-1)^9*b := by
    unfold hn a b;ring
  rw [i,←h,e]
  ring

private theorem c_cert : AtEnd cn := by
  rintro z s U h ⟨k,e⟩
  let a := -11941416-3105008*z^2-26968*z^4+1124*z^6 +
    s*(733844+5970708*z-3648044*z^2+1552504*z^3-373992*z^4+13484*z^5+
      13484*z^6-562*z^7-562*z^8) +
    s^2*(90134-394460*z+935924*z^2-1410860*z^3+1413632*z^4-943316*z^5+
      404492*z^6-101156*z^7+11242*z^8)
  let b := (3091+281*z)*s^2-(5632+5621*z)*s^3
  refine ⟨a+k*b,?_⟩
  have i : cn (z^2) s = 2*(2+s*z*(z+1))*a + 4*(z-1)^9*b := by
    unfold cn a b;ring
  rw [i,←h,e]
  ring

theorem certificates {X s U W : ℤ}
    (cp : U.natAbs.Coprime W.natAbs) (l : 2*U=2+s*X*(X+1)) (r : 2*W=2+s*X*(X-1))
    (a : U∣(X-1)^9) (b : W∣(X+1)^9) :
    Q (X^2) s ∣ sn (X^2) s ∧ Q (X^2) s ∣ jn (X^2) s ∧
    Q (X^2) s ∣ cn (X^2) s ∧ Q (X^2) s ∣ hn (X^2) s := by
  have q : Q (X^2) s=4*(U*W) := by
    have e := congrArg₂ (fun i j : ℤ => i*j) l r
    unfold Q
    linarith only [e]
  have test {P : ℤ → ℤ → ℤ} (v : AtEnd P) : Q (X^2) s ∣ P (X^2) s := by
    obtain ⟨u,e⟩ := v l a
    have r' : 2*W=2+s*(-X)*(-X+1) := by linarith only [r]
    have b' : W∣(-X-1)^9 := by rw [show (-X-1)^9= -(X+1)^9 by ring];exact dvd_neg.mpr b
    obtain ⟨w,f⟩ := v r' b'
    rw [neg_sq] at f
    have de : W ∣ U*u := ⟨w,by linarith only [e,f]⟩
    have d : U*W ∣ U*u := by
      rw [←Int.natAbs_dvd,Int.natCast_dvd,Int.natAbs_mul]
      apply cp.mul_dvd_of_dvd_of_dvd
      · rw [Int.natAbs_mul];exact dvd_mul_right _ _
      rwa [←Int.natCast_dvd,Int.natAbs_dvd]
    rw [q,e,mul_assoc]
    exact mul_dvd_mul_left _ d
  exact ⟨test s_cert,test j_cert,test c_cert,test h_cert⟩

#print axioms certificates
end ErdosWoods.Three.Benelux.Dividing.Ends.Ten
