import Three.BeneluxCenterTraceDivisor

/-!
# The endpoints when the center divides a ninth power

There is no coprimality requirement on the complementary factors.
For even multipliers both branches give the same endpoint jumps.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared
open Dividing.Nine

theorem even_split {x y s V B : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x ∣ y) (m : y+1=(x+1)*V) (r : x+2 ∣ y+2)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (even : Even s) (cap : (x+1)^9=(y+1)*B) :
    (∃ R S : ℕ, 1<R ∧ 1<S ∧ x+1=R*S ∧ R.Coprime S ∧ V=R^8 ∧ B=S^8) ∨
    (8∣x+1 ∧ s%32=2 ∧ ∃ Z : ℕ, 0<Z ∧ 16∣Z ∧ Z∣V ∧ Z∣B ∧ Z∣(x+1)^2 ∧
      V+B=2*(x+1)^4+Z*((x+1)^2-1)^2 ∧ (4*Z-25)^15<V^2 ∧ (4*Z-25)^15<B^2) := by
  rcases even_factors hx lt same l m r gap even cap with
    ⟨R,S,rp,rs,xs,co,v,b⟩|⟨R,S,rp,rs,xs,co,b,v⟩|⟨dx,t⟩
  · exact .inl ⟨R,S,rp,by omega,xs,co,v,b⟩
  · exact .inl ⟨S,R,by omega,rp,xs.trans (mul_comm _ _),co.symm,v,b⟩
  have mod32 (dv : 16∣V) : s%32=2 := by
    have a : 2*V+s=2+s*(x+1)^2 := by
      apply Nat.eq_of_mul_eq_mul_left (show 0<x+1 by omega)
      linarith only [m,gap,Nat.sub_add_cancel lt.le]
    have d : 64∣s*(x+1)^2 := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd dx 2) _
    omega
  right
  rcases t with t|t
  · obtain ⟨Z,z,e,p,q,g,i,a,b⟩ := t.bounds dx
    exact ⟨dx,mod32 (e.trans p),Z,z,e,p,q,g,i,a,b⟩
  obtain ⟨Z,z,e,q,p,g,i,b,a⟩ := t.bounds dx
  exact ⟨dx,mod32 (e.trans p),Z,z,e,p,q,g,(add_comm _ _).trans i,a,b⟩

theorem ninth_endpoints {x y s : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (even : Even s) (cap : y+1∣(x+1)^9) :
    (¬ y∣x^8) ∧ (¬ y+2∣(x+2)^8) ∧ ¬(y∣x^16 ∧ y+2∣(x+2)^16) := by
  obtain ⟨V,mid⟩ := m
  obtain ⟨B,c⟩ := cap
  obtain ⟨h,eh⟩ := even
  have g : y-x=x*(x+1)*(x+2)*h := by rw [eh] at gap;linarith only [gap]
  rcases even_split hx lt same l mid r gap ⟨h,eh⟩ c with
    ⟨R,S,a,b,xs,co,v,_⟩|⟨_,_,Z,z,ze,_,_,_,sum,bound,_⟩
  · have high := dividing_start hx lt same l ⟨V,mid⟩ r
    exact Regular.jumps (by omega) lt l r a b co xs (by rw [mid,v]) g
  obtain ⟨U,l⟩ := l
  obtain ⟨W,r⟩ := r
  have low := Nat.le_of_dvd z ze
  have d := trace_divisor hx lt l r mid c g low sum
  have vp : 1<V := Nat.lt_of_mul_lt_mul_left (a:=x+1) (by rw [mul_one,←mid];omega)
  exact Regular.of_small_divisor hx vp l r mid d (by omega) bound

#print axioms even_split
#print axioms ninth_endpoints
end ErdosWoods.Three.Benelux.Shared
