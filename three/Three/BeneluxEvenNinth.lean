import Three.BeneluxOrbitJump
import Three.BeneluxRegularForty
import Three.BeneluxTraceLower
import Three.BeneluxRegularSixtySix
import Three.BeneluxHalfCenter

/-!
# An even center dividing the ninth power

Both cases force X to be at least 2¹⁰⁵. An even center outside the
multiples of sixty can occur only on the orbit through zero.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 500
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
theorem even_center_orbit {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) (even : 2∣x+1) (cap : y+1∣(x+1)^9)
    (miss : ¬60∣x+1) :
    8∣x+1 ∧ ∃ V B Z n : ℕ, y+1=(x+1)*V ∧ (x+1)^9=(y+1)*B ∧
      0<Z ∧ 16∣Z ∧ V+B=2*(x+1)^4+Z*((x+1)^2-1)^2 ∧
      66≤n ∧ ¬8∣n+1 ∧ ¬9∣n+1 ∧ ¬21∣n+1 ∧ ¬33∣n+1 ∧ ¬49∣n+1 ∧
      ((∀ p : ℕ, p.Prime → p∣n+1 → p∣Z) ∧
       (if 4∣n+1 then 8 else if 2∣n+1 then 7 else 6) ≤ (x+1).primeFactors.card ∧
       (let k := if 2∣n+1 then (n+1)/2 else if 4∣n then n+1 else 2*n+1
        Z < 5*(k/4+1)*4^(k/4)) ∧
       (n+1).primeFactorsList.length≤3 ∧
       (n+1∣Z ∨ ∃ p : ℕ, p.Prime ∧ n+1=p^3) ∧
       (2∣n+1 → ∃ p : ℕ, 41<p ∧ p.Prime ∧ p∣Z ∧ (n+1=2*p ∨ n+1=4*p)) ∧
       (Odd (n+1) → (n+1).Prime ∨
         (∃ p q : ℕ, n+1=p*q ∧ p.Prime ∧ q.Prime ∧ p≤q ∧ p%4=3) ∨
         (∃ p q r : ℕ, n+1=p*q*r ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧ p≤q ∧ q≤r ∧
           p%4=3 ∧ q%4=3 ∧ r < 2*(p*q/4)+3 ∧ Z^2 < 2^(p+1) ∧ 23≤p ∧
           (n+1∣Z → 47≤p) ∧ (47≤p ∨ n+1=p^3))) ∧
       (∀ p : ℕ, p.Prime → ¬p^4∣2*n+1) ∧
       (∀ p : ℕ, p.Prime → p^2∣2*n+1 → 2*n+1<p^4) ∧
       (4≤(2*n+1).primeFactorsList.length →
         ∃ p m r : ℕ, 2*n+1=p*(r*m) ∧ p=(2*n+1).minFac ∧ p.Prime ∧ r.Prime ∧
           p%4=3 ∧ 2≤m.primeFactorsList.length ∧
           ∀ q, q.Prime → q∣m → p<q ∧ q≤r ∧ q%8=1 ∧ (p*q)^2≤2*n+1) ∧
       (5≤(2*n+1).primeFactorsList.length →
         ∃ p q v : ℕ, 2*n+1=p*v ∧ p=(2*n+1).minFac ∧ q=v.minFac ∧
           p%4=3 ∧ p<q ∧ q%8=1 ∧ (p∣q-1 ∨ p∣q+1) ∧ 6*p≤q+1 ∧
           p*(6*p-1)^4 ≤ 2*n+1)) ∧
      (∀ p : ℕ, p.Prime → p∣n+1 → p≠2 → p≤41 → ¬2∣n+1 ∧ p∣Z ∧ p%4=3) ∧
      (¬5∣2*n+1 ∧ ¬13∣2*n+1 ∧ ¬29∣2*n+1 ∧ ¬37∣2*n+1) ∧
      (¬9∣2*n+1 ∧ ¬21∣2*n+1 ∧ ¬33∣2*n+1 ∧ ¬49∣2*n+1) ∧
      IsSquare (Z*(n+1)) ∧ IsSquare (V*(n+1)) ∧ IsSquare (B*(n+1)) ∧
      2^3196<Z^(1+4*n) ∧ (4*Z-25)^453<(Z^(1+4*n))^2 ∧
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
  · obtain ⟨Z,n,p,d,f,i,j,h9,h21,h33,h49,pr,sm,oth,more,u,v,w,t,k,b,e⟩ := a.parameters dx
    exact ⟨Z,n,mid,c,p,d,f,i,j,h9,h21,h33,h49,pr,sm,oth,more,u,v,w,t,k,b,e⟩
  obtain ⟨Z,n,p,d,f,i,j,h9,h21,h33,h49,pr,sm,oth,more,u,w,v,t,k,e,b⟩ := a.parameters dx
  exact ⟨Z,n,mid,c,p,d,(add_comm _ _).trans f,i,j,h9,h21,h33,h49,pr,sm,oth,more,u,v,w,t,k,b,e⟩

theorem even_center_index {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) (even : 2∣x+1) (cap : y+1∣(x+1)^9)
    (miss : ¬60∣x+1) :
    8∣x+1 ∧ ∃ V B Z n : ℕ, y+1=(x+1)*V ∧ (x+1)^9=(y+1)*B ∧
      0<Z ∧ 16∣Z ∧ V+B=2*(x+1)^4+Z*((x+1)^2-1)^2 ∧ 26≤n ∧ ¬8∣n+1 ∧
      IsSquare (Z*(n+1)) ∧ IsSquare (V*(n+1)) ∧ IsSquare (B*(n+1)) ∧
      Z^(1+4*n)≤V ∧ Z^(1+4*n)≤B := by
  obtain ⟨dx,V,B,Z,n,mid,c,p,d,f,i,j,_,_,_,_,_,_,_,_,u,v,w,_,_,b,e⟩ :=
    even_center_orbit hx lt same l m r even cap miss
  exact ⟨dx,V,B,Z,n,mid,c,p,d,f,by omega,j,u,v,w,b,e⟩

theorem even_center_799 {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) (even : 2∣x+1) (cap : y+1∣(x+1)^9)
    (miss : ¬60∣x+1) :
    8∣x+1 ∧ 2^799<x+1 ∧ (¬y∣x^227) ∧ (¬y+2∣(x+2)^227) ∧
    ¬(y∣x^454 ∧ y+2∣(x+2)^454) := by
  obtain ⟨dx,V,B,Z,n,mid,c,p,d,f,_,_,_,_,_,_,_,_,_,_,_,_,_,height,bound,v,b⟩ :=
    even_center_orbit hx lt same l m r even cap miss
  have prod : V*B=(x+1)^8 := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<x+1)
    rw [←mul_assoc,←mid,←c,pow_succ' (x+1) 8]
  have big : (2^799)^8 < (x+1)^8 := by
    rw [←prod,show ((2:ℕ)^799)^8=2^3196*2^3196 by decide +kernel]
    exact Nat.mul_lt_mul_of_lt_of_le (height.trans_le v) (height.trans_le b).le
      ((Nat.pow_pos p).trans_le b)
  have vp : 1<V := Nat.lt_of_mul_lt_mul_left (a:=x+1) (by rw [mul_one,←mid];omega)
  have high := dividing_start hx lt same l m r
  obtain ⟨s,_,gap⟩ := dividing_gap_1155 (by omega) lt same l m r
  have ev : Even s := by
    by_contra neg
    have := sixteen_endpoints hx lt same m gap (by rw [Nat.even_iff] at neg;omega)
    have a : (x+1)^2=x*(x+2)+1 := by ring
    have h : 2∣(x+1)^2 := dvd_pow even (by decide)
    omega
  obtain ⟨h,eh⟩ := ev
  have g : y-x=x*(x+1)*(x+2)*h := by rw [eh] at gap;linarith only [gap]
  obtain ⟨U,left⟩ := l
  obtain ⟨W,right⟩ := r
  have div := trace_divisor hx lt left right mid c g (Nat.le_of_dvd p d) f
  refine ⟨dx,lt_of_not_ge (fun a => big.not_ge (Nat.pow_le_pow_left a 8)),?_⟩
  exact Regular.of_small_divisor_odd (by decide : 0<226) hx vp left right mid div
    (by omega) (bound.trans_le (Nat.pow_le_pow_left v 2))

theorem odd_center_938 {x y s : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) (cap : y+1∣(x+1)^9)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (ox : (x+1)%2=1) (os : s%4=2) :
    2^938<x+1 ∧ ((x+1)%40=1 ∨ (x+1)%40=11 ∨ (x+1)%40=29 ∨ (x+1)%40=39) ∧ (¬y∣x^215) ∧ (¬y+2∣(x+2)^215) ∧
    ¬(y∣x^430 ∧ y+2∣(x+2)^430) := by
  obtain ⟨_,_,V,B,_,mid,c,_⟩ := Dividing.center_factors hx lt same l m r gap cap
  obtain ⟨h,eh⟩ := Nat.even_iff.mpr (by omega : s%2=0)
  have g : y-x=x*(x+1)*(x+2)*h := by rw [eh] at gap;linarith only [gap]
  have result {R S : ℕ} (xs : x+1=R*S) (co : R.Coprime S) (rp : 1<R) (sp : 1<S)
      (u : V=R^8) := And.intro
    (Regular.odd_jumps hx lt same l r xs co rp sp (by rw [mid,u]) g ox (by omega))
    (Regular.odd_forty hx lt same l r xs co rp sp (by rw [mid,u]) g ox (by omega))
  rcases even_factors hx lt same l mid r gap ⟨h,eh⟩ c with
    ⟨R,S,rp,rs,xs,co,u,_⟩|⟨R,S,rp,rs,xs,co,_,u⟩|⟨dx,_⟩
  · obtain ⟨⟨big,_,more⟩,res⟩ := result xs co rp (by omega) u
    exact ⟨big,res,more⟩
  · obtain ⟨⟨big,_,more⟩,res⟩ := result (xs.trans (mul_comm _ _)) co.symm (by omega) rp u
    exact ⟨big,res,more⟩
  omega

#print axioms even_center_orbit
#print axioms even_center_799
#print axioms odd_center_938
#print axioms even_center_index
#print axioms even_center_cases
#print axioms even_center_ninth
end ErdosWoods.Three.Benelux.Shared
