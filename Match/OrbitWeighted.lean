import Match.OrbitSignedFactor

/-!
# Rational residues of a factor

Suppose AC is a quotient, A and B are coprime and A ≡ ±B modulo a
neighbour a. Then BC ≡ ±1 at the same neighbour. Expanding A and BC
around these residues, the two main coefficients must agree if B is
small. Coprimality rules out the resulting coefficients.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 2000
namespace ErdosWoods.Three.PowerSpacing

private theorem weighted_coeff {u v a b s B : ℕ} (up : 0<u) (vp : 0<v) (bp : 0<B)
    (lo : 1155≤s) (large : 5*s*B^2≤a)
    (side : b=a+1 ∨ b=a+2 ∨ b+1=a ∨ b+2=a)
    (id : 2*(u*v)*a+2*(u+B*v)=s*B*b ∨ 2*(u*v)*a=s*B*b+2*(u+B*v)) :
    2*(u*v)=s*B := by
  have ub : s*B*b≤s*B*a+2*(s*B) := by
    linarith only [Nat.mul_le_mul_left (s*B) (show b≤a+2 by omega)]
  have lb : s*B*a≤s*B*b+2*(s*B) := by
    linarith only [Nat.mul_le_mul_left (s*B) (show a≤b+2 by omega)]
  have tb : s*B≤s*B*B := Nat.le_mul_of_pos_right _ bp
  have bs : 1155*B≤s*B := Nat.mul_le_mul_right _ lo
  have scale : 5*(s*B*B)≤a := by linarith only [large]
  have sum : 2*(u+B*v) ≤ 2*(u*v)*(2*B) := by
    have pu : u ≤ u*(B*v) := Nat.le_mul_of_pos_right _ (by positivity)
    have pv : B*v ≤ u*(B*v) := Nat.le_mul_of_pos_left _ up
    linarith only [pu,pv]
  rcases lt_trichotomy (2*(u*v)) (s*B) with h|h|h
  · have z := Nat.mul_le_mul_right a (show 2*(u*v)+1≤s*B by omega)
    rw [add_mul,one_mul] at z
    have d : 2*(u*v)*(2*B) ≤ 2*(s*B*B) := by
      linarith only [Nat.mul_le_mul_right (2*B) h.le]
    omega
  · exact h
  have z := Nat.mul_le_mul_right (a-2*B) (show s*B+1≤2*(u*v) by omega)
  rw [Nat.mul_sub,Nat.mul_sub,add_mul,one_mul] at z
  have aa : 2*(u*v)*(2*B) ≤ 2*(u*v)*a := Nat.mul_le_mul_left _ (by omega)
  rw [show (s*B+1)*(2*B)=2*(s*B*B)+2*B by ring] at z
  omega

private theorem weighted_end {u v s B d : ℕ} (up : 0<u) (vp : 0<v) (bp : 0<B)
    (lo : 1155≤s) (dp : 0<d) (co : u.Coprime B)
    (h : 2*(u*v)=s*B) (end_eq : u+B*v=d*(u*v)) : False := by
  have uv : u=v := by
    have du : u∣u+B*v := by rw [end_eq];exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have dv : v∣u+B*v := by rw [end_eq];exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    exact Nat.dvd_antisymm (co.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_right dvd_rfl).mpr du))
      ((Nat.dvd_add_iff_left (dvd_mul_left _ _)).mpr dv)
  subst v
  have db : B∣2 := (co.symm.pow_right 2).dvd_of_dvd_mul_right (by
    rw [pow_two,h];exact dvd_mul_left _ _)
  have b2 := Nat.le_of_dvd (by decide : 0<2) db
  have u3 : u≤3 := by
    apply Nat.le_of_mul_le_mul_right _ up
    have := Nat.le_mul_of_pos_left (u*u) dp
    linarith only [this,end_eq,Nat.mul_le_mul_right u b2]
  have b := Nat.le_mul_of_pos_right s bp
  have t := Nat.mul_le_mul u3 u3
  omega

private theorem weighted_grid {u v a b s B : ℕ} (up : 0<u) (vp : 0<v) (bp : 0<B)
    (lo : 1155≤s) (co : u.Coprime B) (large : 5*s*B^2≤a)
    (side : b=a+1 ∨ b=a+2 ∨ b+1=a ∨ b+2=a)
    (id : 2*(u*v)*a+2*(u+B*v)=s*B*b ∨ 2*(u*v)*a=s*B*b+2*(u+B*v)) : False := by
  have h := weighted_coeff up vp bp lo large side id
  rw [←h] at id
  have g : u+B*v=1*(u*v) ∨ u+B*v=2*(u*v) := by
    rw [one_mul]
    rcases side with e|e|e|e
    · rw [e,mul_add _ a,mul_one] at id
      omega
    · rw [e,mul_add _ a,mul_two] at id
      omega
    · rw [←e,mul_add _ b,mul_one] at id
      omega
    · rw [←e,mul_add _ b,mul_two] at id
      omega
  rcases g with g|g <;> exact weighted_end up vp bp lo (by decide) co h g


theorem weighted_factor {a b s A B C : ℕ} (lo : 1155≤s)
    (side : b=a+1 ∨ b=a+2 ∨ b+1=a ∨ b+2=a)
    (ap : 0<A) (bp : 0<B) (cp : 1<C) (ab : A≠B) (co : A.Coprime B)
    (eq : 2*(A*C)=2+s*a*b) (per : A*C ≡ 1 [MOD a])
    (sign : A ≡ B [MOD a] ∨ a∣A+B) : a < 5*s*B^2 := by
  by_contra! large
  have sb := Nat.le_mul_of_pos_right s bp
  have sb' := Nat.le_mul_of_pos_right (s*B) bp
  have t : 5*(s*B*B)≤a := by linarith only [large]
  have bm : B<a := by have := Nat.mul_le_mul_right B lo; omega
  have cp' : 1<B*C := cp.trans_le (Nat.le_mul_of_pos_left _ bp)
  have nz : 0<a := by omega
  rcases sign with pos|neg
  · have ba : B<A := by
      by_contra! h
      exact ab (pos.eq_of_lt_of_lt (by omega) bm)
    have pos' : B*C ≡ 1 [MOD a] := (pos.mul_right C).symm.trans per
    obtain ⟨u,m⟩ := (Nat.modEq_iff_dvd' ba.le).mp pos.symm
    obtain ⟨v,n⟩ := (Nat.modEq_iff_dvd' cp'.le).mp pos'.symm
    have hu : A=a*u+B := by omega
    have hv : B*C=a*v+1 := by omega
    have up : 0<u := Nat.pos_of_dvd_of_pos ⟨a,by rw [mul_comm];exact m⟩ (by omega : 0<A-B)
    have vp : 0<v := Nat.pos_of_dvd_of_pos ⟨a,by rw [mul_comm v a];exact n⟩ (by omega : 0<B*C-1)
    have du : u.Coprime B := by
      have da : u.gcd B∣A := by
        rw [hu]
        exact dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _) (Nat.gcd_dvd_right _ _)
      exact Nat.dvd_one.mp ((Nat.dvd_gcd da (Nat.gcd_dvd_right u B)).trans
        (by rw [co.gcd_eq_one]))
    apply weighted_grid up vp bp lo du large side
    left
    apply Nat.eq_of_mul_eq_mul_left nz
    have tt : A*(B*C)=(a*u+B)*(a*v+1) := by rw [hu,hv]
    linarith only [tt,congrArg (fun z => z*B) eq]
  · have neg' : a∣B*C+1 := by
      rw [add_comm]
      exact ((per.add_right (B*C)).dvd_iff dvd_rfl).mp (by
        simpa only [add_mul] using dvd_mul_of_dvd_left neg C)
    obtain ⟨u,hu⟩ := neg
    obtain ⟨v,hv⟩ := neg'
    have up : 0<u := Nat.pos_of_dvd_of_pos ⟨a,by rw [mul_comm];exact hu⟩ (by omega : 0<A+B)
    have vp : 0<v := Nat.pos_of_dvd_of_pos ⟨a,by rw [mul_comm v a];exact hv⟩ (by omega : 0<B*C+1)
    have du : u.Coprime B := by
      have da : u.gcd B∣A := (Nat.dvd_add_iff_left (Nat.gcd_dvd_right u B)).mpr
        (by rw [hu];exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)
      exact Nat.dvd_one.mp ((Nat.dvd_gcd da (Nat.gcd_dvd_right u B)).trans
        (by rw [co.gcd_eq_one]))
    apply weighted_grid up vp bp lo du large side
    right
    apply Nat.eq_of_mul_eq_mul_left nz
    have tt : A*(B*C)+B+C*B*B+A=(a*u)*(a*v) := by rw [←hu,←hv];ring
    linarith only [tt,congrArg (fun z => z*B) eq,hu,congrArg (fun z => z*B) hv]

end ErdosWoods.Three.PowerSpacing

namespace ErdosWoods.Three

open PowerSpacing
open private product from Match.OrbitOrders
open private adjacent from Match.PowerOrder

theorem match_factor_residue {x y i k s A B C : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (hi : i<3) (hk : k<3) (adj : i+1=k ∨ k+1=i)
    (v : y+i=(x+i)*(A*C)) (ap : 0<A) (bp : 0<B) (cp : 1<C)
    (ab : A≠B) (co : A.Coprime B) (sign : A ≡ B [MOD x+k] ∨ x+k∣A+B) :
    x+k < 5*s*B^2 := by
  have hx := (ConcentratedSupport.gap_floor lt same div gap).1
  have lo := (ConcentratedSupport.gap_floor lt same div gap).2
  obtain ⟨_,_,side,eq⟩ := product lt (by omega) hi hk adj gap v
  exact weighted_factor (by omega) side ap bp cp ab co eq (adjacent lt (div k hk) v adj) sign

#print axioms match_factor_residue
end ErdosWoods.Three
