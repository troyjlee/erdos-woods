import Match.ExcessRatio

/-!
# A common divisor in the fourth-power congruence

Write N = h−δ = C² n. If δ⁴ E C = R + k h then R + δ k
is divisible by C times any common divisor of C and E. This lets
us compare C with R while keeping the actual gap multiplier.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ErdosWoods.Three
open Benelux Benelux.Shared

namespace SharedExcess
variable {C E R h δ n g s X Y V N : ℕ}

theorem comparison (cp : 0<C) (rp : 0<R) (ep : 0<E)
    (dp : 0<δ) (hdef : C^2*n+δ=h)
    (cong : R≡δ^4*(E*C) [MOD h]) (ge : g∣E) (gc : g∣C)
    (large : 4*δ^5*E<h*g) : 3*C*g≤4*R := by
  by_cases bigger : δ^4*(E*C)≤R
  · have a : C*g ≤ R := calc
      _ ≤ C*E := Nat.mul_le_mul_left _ (Nat.le_of_dvd ep ge)
      _ = E*C := mul_comm _ _
      _ ≤ δ^4*(E*C) := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ _ := bigger
    rw [mul_assoc]
    omega
  obtain ⟨k,u⟩ := (Nat.modEq_iff_dvd' (le_of_not_ge bigger)).mp cong
  have eq : R+δ*k+C*g*(k*(C/g)*n)=δ^4*(E*C) := by
    rw [show C*g*(k*(C/g)*n)=k*C*(g*(C/g))*n by ring,Nat.mul_div_cancel' gc]
    rw [show δ^4*(E*C)=R+h*k by omega,←hdef]
    ring
  have whole : C*g ∣ R+δ*k+C*g*(k*(C/g)*n) := by
    rw [eq,mul_comm E]
    exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul (dvd_refl C) ge) _
  have d : C*g ∣ R+δ*k := (Nat.dvd_add_iff_left (dvd_mul_right (C*g) (k*(C/g)*n))).mpr whole
  have small := Nat.le_of_dvd (by omega : 0<R+δ*k) d
  have payment : h*(4*(δ*k)) ≤ 4*δ^5*E*C := by
    calc
      _ = 4*δ*(h*k) := by ring
      _ ≤ 4*δ*(δ^4*(E*C)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have b : 4*(δ*k)<C*g := by
    apply Nat.lt_of_mul_lt_mul_left (a:=h)
    exact payment.trans_lt ((Nat.mul_lt_mul_of_pos_right large cp).trans_eq (by ring))
  rw [mul_assoc]
  omega

theorem split (large : 1000≤X) (vp : 0<V) (v : Y=X*V)
    (e : E=tenExcess X Y) (fresh : ¬V∣X^8) (hn : N+δ=h) (np : 0<N)
    (cop : h.Coprime δ) (form : δ*V+N=h*X^2) (ds : δ≤2) (dp : 0<δ)
    (ge : g∣E) (gp : g∣highPart X Y) :
    h*g≤4*δ^5*E ∨ X^2*g≤3*E*h^3 := by
  have xp : 0<X := by omega
  have hp : 0<h := by omega
  have ep : 0<E := e.symm ▸ tenExcess_pos (X:=X) (show 0<Y by rw [v];positivity)
  obtain ⟨G,C,gpos,cp,eq,gx,cx,cg,pc,_⟩ := High.split_center xp vp v
    (e.trans (tenExcess_center xp v))
  obtain ⟨n,R,_,rp,nn,r,_,cong,_⟩ := High.reduced vp np eq gpos cp gx cx cg hn cop form fresh
  rcases le_or_gt (h*g) (4*δ^5*E) with low|high
  · exact .inl low
  right
  have u := comparison cp rp ep dp (nn ▸ hn : C^2*n+δ=h) cong ge (gp.trans pc) high
  have near : 4*(h*X^2) ≤ 9*V := by
    have b := Nat.mul_le_mul_left h (Nat.pow_le_pow_left (show 5≤X by omega) 2)
    linarith only [b,form,Nat.mul_le_mul_right V ds,hn,dp]
  apply le_of_mul_le_mul_right _ (show 0<3*C*h by positivity)
  calc
    _ = (h*X^2)*(3*C*g) := by ring
    _ ≤ (h*X^2)*(4*R) := Nat.mul_le_mul_left _ u
    _ = 4*(h*X^2)*R := by ring
    _ ≤ 9*V*R := Nat.mul_le_mul_right _ near
    _ = 9*E*C*N^4 := by rw [eq,←r];ring
    _ ≤ 9*E*C*h^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by ring

theorem alternatives (large : 1000≤X) (vp : 0<V) (v : Y=X*V)
    (e : E=tenExcess X Y) (fresh : ¬V∣X^8) (lo : 1155≤s) (gap : 2*V+(s-2)=s*X^2)
    (ge : g∣E) (gp : g∣highPart X Y) :
    s*g≤128*E ∨ X^2*g≤3*E*s^3 := by
  by_cases even : 2∣s
  · have f : 1*V+(s/2-1)=(s/2)*X^2 := by
      rw [show s=2*(s/2) by omega,mul_assoc] at gap
      omega
    rcases split large vp v e fresh (show s/2-1+1=s/2 by omega)
      (by omega) (by simp) f (by decide) (by decide) ge gp with a|b
    · left
      rw [show s=2*(s/2) by omega,mul_assoc]
      omega
    exact .inr (b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
  exact split large vp v e fresh (show s-2+2=s by omega) (by omega)
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))) gap (by decide) (by decide) ge gp

end SharedExcess

theorem match_excess_split {x y s g : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (ge : g∣tenExcess (x+1) (y+1)) (gp : g∣highPart (x+1) (y+1)) :
    let E := tenExcess (x+1) (y+1)
    s*g≤128*E ∨ (x+1)^2*g≤3*E*s^3 := by
  have hx : 0<x := by
    have d : x∣y := div 0 (by decide)
    by_contra! h
    rw [show x=0 by omega,zero_dvd_iff] at d
    omega
  have start := dividing_start hx lt same (div 0 (by decide)) (div 1 (by decide))
    (div 2 (by decide))
  obtain ⟨u,lo,gu,_⟩ := high_data lt same div
  have h := Nat.eq_of_mul_eq_mul_left (show 0<x*(x+1)*(x+2) by positivity)
    (gu.symm.trans gap)
  subst u
  obtain ⟨V,v⟩ := div 1 (by decide)
  have vp : 0<V := Nat.pos_of_mul_pos_left (v ▸ (by omega : 0<y+1))
  have fresh : ¬V∣(x+1)^8 := by
    intro d
    apply match_no_center_nine lt same div
    rw [v,pow_succ' (x+1) 8]
    exact Nat.mul_dvd_mul (dvd_refl _) d
  exact SharedExcess.alternatives (by omega) vp v rfl fresh lo
    (Excess.form lt v (by omega) gap) ge gp

#print axioms match_excess_split
end ErdosWoods.Three
