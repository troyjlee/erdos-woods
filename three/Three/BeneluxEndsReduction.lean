import Three.BeneluxEndsCongruence
import Three.BeneluxEndsFinite
import Three.BeneluxEndsLow
import Three.BeneluxEndsSound
import Three.BeneluxEvenRank
import Three.BeneluxLiftSound

/-!
# Reducing simultaneous endpoint tenth powers to 31000 centers

The central prime gives residue restrictions on the endpoint quotients.
Apply the cubic bounds, then use the discriminant test if X ≥ 32000.
Only one endpoint per remaining center needs to be tested.
-/

set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Ten

theorem interval {X Y U V W s : ℕ} (xp : 1000≤X) (lo : 1155≤s)
    (same : X.primeFactors=Y.primeFactors) (mid : Y=X*V)
    (eq : 2*V=2+s*(X^2-1)) (cp : U.Coprime W)
    (l : 2*U=2+s*(X*(X+1))) (r : 2*W=2+s*(X*(X-1)))
    (a : U∣(X-1)^9) (b : W∣(X+1)^9) :
    X<32000 ∧ Y<2^71 := by
  have nz := h_nonzero xp lo same mid eq
  have px : 1≤X := by omega
  have pv : 1≤X^2 := by nlinarith
  have l' : 2*(U:ℤ)=2+s*(X:ℤ)*(X+1:ℤ) := by
    rw [mul_assoc (s:ℤ)]
    exact_mod_cast l
  have r' : 2*(W:ℤ)=2+s*(X:ℤ)*(X-1:ℤ) := by
    rw [mul_assoc (s:ℤ)]
    zify [px] at r
    exact r
  have a' : (U:ℤ)∣((X:ℤ)-1)^9 := by zify [px] at a;exact a
  obtain ⟨⟨S,u⟩,⟨J,j⟩,⟨C,c⟩,⟨H,h⟩⟩ :=
    certificates (by simpa using cp) l' r' a' (by exact_mod_cast b)
  rw [mul_comm] at u j c h
  have w : (C-281*H)*Q ((X:ℤ)^2) s=bn ((X:ℤ)^2) s := by
    linarith only [c,h,subtract ((X:ℤ)^2) s]
  obtain ⟨oj,ob⟩ := center_residues xp lo same mid eq j.symm w
  have z : 1000000≤(X:ℤ)^2 := by exact_mod_cast (show 1000000≤X^2 by nlinarith)
  obtain ⟨cap,first,second,_,m,p,t⟩ := ranges z (by omega) u.symm j.symm c.symm h.symm nz oj ob
  have gap : 2*(Y:ℤ)=2*(X:ℤ)+s*(X:ℤ)*((X:ℤ)^2-1) := by
    rw [mid,Nat.cast_mul]
    zify [pv] at eq
    linarith only [congrArg (fun n : ℤ => (X:ℤ)*n) eq]
  obtain ⟨small,bound⟩ := finite (by omega) (by omega) gap cap first second m p t
  have low : (X:ℤ)<32000 := by
    by_contra! high
    exact low_ne (by nlinarith) (by omega) (small high).le w
  exact ⟨by omega,by exact_mod_cast bound low⟩

end ErdosWoods.Three.Benelux.Dividing.Ends.Ten

namespace ErdosWoods.Three.Benelux.Shared
open Dividing.Ends.Ten

theorem no_tenths_of_checked (ok : Checked 1000 32000) {x y : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) : ¬(y∣x^10 ∧ y+2∣(x+2)^10) := by
  have l : x∣y := div 0 (by decide)
  have m := div 1 (by decide)
  have r := div 2 (by decide)
  have hx : 0<x := by
    by_contra! h
    rw [show x=0 by omega,zero_dvd_iff] at l
    omega
  have large := dividing_start hx lt same l m r
  obtain ⟨s,lo,gap⟩ := dividing_gap_1155 (by omega) lt same l m r
  have det : 2*y=2*x+x*(x+1)*(x+2)*s := by omega
  obtain ⟨U,u⟩ := l
  obtain ⟨V,v⟩ := m
  obtain ⟨W,w⟩ := r
  have h : 2*U=2+s*((x+1)*(x+1+1)) := by
    apply Nat.eq_of_mul_eq_mul_left hx
    linarith only [u,det]
  have i : 2*V=2+s*((x+1)^2-1) := by
    rw [show (x+1)^2-1=x*(x+2) by apply Nat.sub_eq_of_eq_add;ring]
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<x+1)
    linarith only [v,det]
  have k : 2*W=2+s*((x+1)*(x+1-1)) := by
    rw [Nat.add_sub_cancel]
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<x+2)
    linarith only [w,det]
  obtain ⟨up,wp,cp,_⟩ := endpoint_support hx lt
    (same 0 (by decide)).symm.subset (same 2 (by decide)).symm.subset u w gap
  rintro ⟨left,right⟩
  have a : U∣(x+1-1)^9 := by
    rw [u,pow_succ' x 9] at left
    rw [Nat.add_sub_cancel]
    exact Nat.dvd_of_mul_dvd_mul_left hx left
  have b : W∣(x+1+1)^9 := by
    rw [w,pow_succ' (x+2) 9] at right
    exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0<x+2) right
  obtain ⟨xb,yb⟩ := Dividing.Ends.Ten.interval (by omega) lo (same 1 (by decide)) v i cp h k a b
  have ub := Nat.le_of_dvd (by omega : 0<y) (show U∣y by rw [u];exact dvd_mul_left _ _)
  have wb : W<2^71 := by
    have g := Nat.mul_le_mul_right W (by omega : 2≤x+2)
    omega
  exact reject_row (by omega) xb h k a b up wp (by omega) wb (ok _ (by omega) xb)

#print axioms no_tenths_of_checked
end ErdosWoods.Three.Benelux.Shared
