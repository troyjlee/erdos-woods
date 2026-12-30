import Three.BeneluxTraceDyadic
import Three.BeneluxRegularSixtySix
import Three.BeneluxHalfCenter

/-!
# An even center dividing the ninth power

Both cases force X to be at least 2¹⁰⁵. An even center outside the
multiples of sixty can occur only on the orbit through zero.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace ErdosWoods.Three.Benelux.Shared
open Dividing.Nine

private theorem trace_size {X V B : ℕ} (prod : V*B=X^8) (eight : 8∣X)
    (tr : Trace X V B ∨ Trace X B V) :
    2^105≤X ∧ ∃ Z : ℕ, 16≤Z ∧ V+B=2*X^4+Z*(X^2-1)^2 ∧
      (4*Z-25)^157<V^2 := by
  have h : ∃ Z : ℕ, 16≤Z ∧ V+B=2*X^4+Z*(X^2-1)^2 ∧
      (4*Z-25)^157<V^2 ∧ Z^105≤V ∧ Z^105≤B := by
    rcases tr with t|t
    · obtain ⟨Z,z,d,_,_,_,e,a,_,l,r⟩ := t.bounds157 eight
      exact ⟨Z,Nat.le_of_dvd z d,e,a,l,r⟩
    obtain ⟨Z,z,d,_,_,_,e,_,a,r,l⟩ := t.bounds157 eight
    exact ⟨Z,Nat.le_of_dvd z d,(add_comm _ _).trans e,a,l,r⟩
  obtain ⟨Z,z,e,a,l,r⟩ := h
  refine ⟨?_,Z,z,e,a⟩
  have q : (2^105)^8≤X^8 := by
    rw [←prod,show ((2:ℕ)^105)^8=16^105*16^105 by decide]
    have b := Nat.pow_le_pow_left z 105
    exact Nat.mul_le_mul (b.trans l) (b.trans r)
  exact le_of_not_gt (fun k => q.not_gt (Nat.pow_lt_pow_left k (by decide)))

theorem even_center_cases {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) (even : 2∣x+1) (cap : y+1∣(x+1)^9) :
    2^105≤x+1 ∧
      ((60∣x+1 ∧ (¬y∣x^33) ∧ (¬y+2∣(x+2)^33) ∧ ¬(y∣x^66 ∧ y+2∣(x+2)^66)) ∨
       (8∣x+1 ∧ (¬y∣x^79) ∧ (¬y+2∣(x+2)^79) ∧ ¬(y∣x^158 ∧ y+2∣(x+2)^158))) := by
  have high := dividing_start hx lt same l m r
  obtain ⟨s,_,gap⟩ := dividing_gap_1155 (by omega) lt same l m r
  obtain ⟨high,_,V,B,t,mid,c,prod,v,_,_⟩ := Dividing.center_factors hx lt same l m r gap cap
  have ev : Even s := by
    have pos : 0<(x+1)^2 := by positivity
    have d : 2∣(x+1)^2 := dvd_pow even (by decide)
    have e := Nat.prime_two.dvd_mul.mp (by omega : 2∣s*((x+1)^2-1))
    exact even_iff_two_dvd.mpr (e.resolve_right (by omega))
  obtain ⟨h,eh⟩ := ev
  have g : y-x=x*(x+1)*(x+2)*h := by rw [eh] at gap;linarith only [gap]
  rcases even_factors hx lt same l mid r gap ⟨h,eh⟩ c with
    ⟨R,S,rp,rs,xs,co,u,_⟩|⟨R,S,rp,rs,xs,co,_,u⟩|⟨dx,tr⟩
  · obtain ⟨d,p,j⟩ := Regular.sixty_six hx lt same l r xs co rp (by omega)
      (by rw [mid,u]) g even
    exact ⟨p.le,.inl ⟨d,j⟩⟩
  · obtain ⟨d,p,j⟩ := Regular.sixty_six hx lt same l r (xs.trans (mul_comm _ _)) co.symm
      (by omega) rp (by rw [mid,u]) g even
    exact ⟨p.le,.inl ⟨d,j⟩⟩
  obtain ⟨p,Z,low,sum,bound⟩ := trace_size prod dx tr
  obtain ⟨U,left⟩ := l
  obtain ⟨W,right⟩ := r
  have d := trace_divisor hx lt left right mid c g low sum
  have vp : 1<V := Nat.lt_of_mul_lt_mul_left (a:=x+1) (by rw [mul_one,←mid];omega)
  have j := Regular.of_small_divisor_odd (by decide : 0<78) hx vp left right mid d (by omega) bound
  exact ⟨p,.inr ⟨dx,j⟩⟩

theorem even_center_ninth {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) (even : 2∣x+1) (cap : y+1∣(x+1)^9) :
    2^105≤x+1 ∧ (60∣x+1 ∨ 8∣x+1) ∧ (¬y∣x^33) ∧ (¬y+2∣(x+2)^33) ∧
    ¬(y∣x^66 ∧ y+2∣(x+2)^66) := by
  obtain ⟨p,h⟩ := even_center_cases hx lt same l m r even cap
  rcases h with ⟨d,j⟩|⟨d,a,b,c⟩
  · exact ⟨p,.inl d,j⟩
  refine ⟨p,.inr d,fun f => a (f.trans (pow_dvd_pow _ (by decide))),
    fun f => b (f.trans (pow_dvd_pow _ (by decide))),?_⟩
  rintro ⟨u,w⟩
  exact c ⟨u.trans (pow_dvd_pow _ (by decide)),w.trans (pow_dvd_pow _ (by decide))⟩

/-- Outside the regular multiples of sixty one index controls all three
square classes and bounds both complementary factors from below. -/
theorem even_center_index {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) (even : 2∣x+1) (cap : y+1∣(x+1)^9)
    (miss : ¬60∣x+1) :
    8∣x+1 ∧ ∃ V B Z n : ℕ, y+1=(x+1)*V ∧ (x+1)^9=(y+1)*B ∧
      0<Z ∧ 16∣Z ∧ V+B=2*(x+1)^4+Z*((x+1)^2-1)^2 ∧ 26≤n ∧ ¬8∣n+1 ∧
      IsSquare (Z*(n+1)) ∧ IsSquare (V*(n+1)) ∧ IsSquare (B*(n+1)) ∧
      Z^(1+4*n)≤V ∧ Z^(1+4*n)≤B := by
  have high := dividing_start hx lt same l m r
  obtain ⟨s,_,gap⟩ := dividing_gap_1155 (by omega) lt same l m r
  obtain ⟨_,_,V,B,_,mid,c,_,v,_,_⟩ := Dividing.center_factors hx lt same l m r gap cap
  have ev : Even s := by
    have pos : 0<(x+1)^2 := by positivity
    have d : 2∣(x+1)^2 := dvd_pow even (by decide)
    have e := Nat.prime_two.dvd_mul.mp (by omega : 2∣s*((x+1)^2-1))
    exact even_iff_two_dvd.mpr (e.resolve_right (by omega))
  obtain ⟨h,eh⟩ := ev
  have g : y-x=x*(x+1)*(x+2)*h := by rw [eh] at gap;linarith only [gap]
  rcases even_factors hx lt same l mid r gap ⟨h,eh⟩ c with
    ⟨R,S,rp,rs,xs,co,u,_⟩|⟨R,S,rp,rs,xs,co,_,u⟩|⟨dx,tr⟩
  · exact (miss (Regular.sixty hx lt same l r xs co rp (by omega) (by rw [mid,u]) g even)).elim
  · exact (miss (Regular.sixty hx lt same l r (xs.trans (mul_comm _ _)) co.symm
      (by omega) rp (by rw [mid,u]) g even)).elim
  refine ⟨dx,V,B,?_⟩
  rcases tr with a|a
  · obtain ⟨Z,n,p,d,_,_,_,f,i,j,u,v,w,_,b,e⟩ := a.indices dx
    exact ⟨Z,n,mid,c,p,d,f,i,j,u,v,w,b,e⟩
  obtain ⟨Z,n,p,d,_,_,_,f,i,j,u,w,v,_,e,b⟩ := a.indices dx
  exact ⟨Z,n,mid,c,p,d,(add_comm _ _).trans f,i,j,u,v,w,b,e⟩

#print axioms even_center_index
#print axioms even_center_cases
#print axioms even_center_ninth
end ErdosWoods.Three.Benelux.Shared
