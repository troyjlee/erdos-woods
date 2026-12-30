import Three.BeneluxEvenSize
import Three.BeneluxEvenTrace
import Three.BeneluxCenterEndpoints

/-! # Forced endpoint jumps of even ninth-power triples -/

set_option autoImplicit false
set_option maxHeartbeats 850000
namespace ErdosWoods.Three.Benelux.Regular

private theorem compare {x y V U W : ℕ} (hx : 0<x) (vp : 1<V)
    (l : y=x*U) (r : y+2=(x+2)*W) (ey : y+1=(x+1)*V) :
    V ≤ U ∧ V ≤ 2*W ∧ V^2 ≤ U*W := by
  have m : (x+1)^2=1+x*(x+2) := by ring
  have e : U*W*(x*(x+2))+1=V^2*(x+1)^2 := by
    have p := congrArg₂ (fun a b : ℕ => a*b) l r
    calc
      _ = (y+1)^2 := by linarith only [p]
      _ = _ := by rw [ey];ring
  refine ⟨?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hx
    linarith only [l,ey,vp]
  · apply Nat.le_of_mul_le_mul_left _ (show 0<x+2 by omega)
    linarith only [r,ey,Nat.zero_le (x*V)]
  apply Nat.le_of_mul_le_mul_right _ (show 0<x*(x+2) by positivity)
  rw [m] at e
  linarith only [e,Nat.pow_le_pow_left vp 2]

private theorem cancel {u a k : ℕ} (ha : 0<a) (d : a*u ∣ a^(k+1)) :
    u ∣ a^k := by
  rw [pow_succ'] at d
  exact Nat.dvd_of_mul_dvd_mul_left ha d

private theorem small {z a D k : ℕ} (kp : 0<k) (dp : 0<D) (g : z.gcd a ∣ D)
    (h : z ∣ a^k) : z ≤ D^k :=
  Nat.le_of_dvd (by positivity) ((Dividing.gcd_power kp h).trans (pow_dvd_pow_of_dvd g k))

theorem of_small_divisor19 {x y V U W D : ℕ} (hx : 0<x) (vp : 1<V)
    (l : y=x*U) (r : y+2=(x+2)*W) (ey : y+1=(x+1)*V)
    (d : (U*W).gcd (x*(x+2)) ∣ D) (lb : 4≤D) (ub : D^19<V^2) :
    (¬y ∣ x^10) ∧ (¬y+2 ∣ (x+2)^10) ∧ ¬(y ∣ x^20 ∧ y+2 ∣ (x+2)^20) := by
  have dp : 0<D := by omega
  have j : 2*D^9<V := by
    by_contra! h
    linarith only [Nat.pow_le_pow_left h 2,Nat.mul_le_mul_right (D^18) lb,ub]
  obtain ⟨a,b,c⟩ := compare hx vp l r ey
  have rp : 0<x+2 := by omega
  refine ⟨?_,?_,?_⟩
  · intro h
    rw [l] at h
    have g : U.gcd x ∣ D := dvd_trans (Nat.dvd_gcd
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) W)
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) (x+2))) d
    have := small (by decide : 0<9) dp g (cancel hx h)
    omega
  · intro h
    rw [r] at h
    have g : W.gcd (x+2) ∣ D := dvd_trans (Nat.dvd_gcd
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) U)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) x)) d
    have := small (by decide : 0<9) dp g (cancel rp h)
    omega
  rintro ⟨h₁,h₂⟩
  rw [l] at h₁
  rw [r] at h₂
  have v : U*W ∣ (x*(x+2))^19 := by
    rw [mul_pow]
    exact Nat.mul_dvd_mul (cancel hx h₁) (cancel rp h₂)
  exact (Nat.not_le_of_lt ub) (c.trans (small (by decide) dp d v))

/-- The two smaller endpoints divide the corresponding larger endpoints.
Neither tenth power suffices in the other direction, and at least one
of the twentieth powers fails. Only the indicated factorizations are
needed, independently of any support conditions. -/
theorem jumps19 {x y R S s : ℕ} (high : 1000≤x+1) (lt : x<y)
    (left : x ∣ y) (right : x+2 ∣ y+2) (hr : 1<R) (hs : 1<S)
    (cop : R.Coprime S) (ex : x+1=R*S) (ey : y+1=(x+1)*R^8)
    (gap : y-x=x*(x+1)*(x+2)*s) :
    (¬y ∣ x^10) ∧ (¬y+2 ∣ (x+2)^10) ∧ ¬(y ∣ x^20 ∧ y+2 ∣ (x+2)^20) := by
  obtain ⟨U,l⟩ := left
  obtain ⟨W,r⟩ := right
  have hx : 0<x := by omega
  obtain ⟨t,te,d⟩ := triple hx l r ex ey gap lt
  have id : (R:ℤ)^4-S^4=t*((R:ℤ)^2*S^2-1) := by
    have k : (x:ℤ)+1=R*(S:ℤ) := by exact_mod_cast ex
    rw [show (R:ℤ)^2*S^2-1=x*((x:ℤ)+2) by rw [←mul_pow,←k];ring]
    exact te
  let D := (4*t^2-25).natAbs
  obtain ⟨lb,ub⟩ := size19 hr hs (by omega) cop id
  change 4≤D at lb
  change D^19<R^16 at ub
  have vp : 1<R^8 := by nlinarith only [Nat.pow_le_pow_left hr 8]
  exact of_small_divisor19 hx vp l r ey d lb (by rw [←pow_mul];exact ub)

#print axioms jumps19
end ErdosWoods.Three.Benelux.Regular

namespace ErdosWoods.Three.Benelux.Shared
open Dividing.Nine

theorem even_split19 {x y s V B : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x ∣ y) (m : y+1=(x+1)*V) (r : x+2 ∣ y+2)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (even : Even s) (cap : (x+1)^9=(y+1)*B) :
    (∃ R S : ℕ, 1<R ∧ 1<S ∧ x+1=R*S ∧ R.Coprime S ∧ V=R^8 ∧ B=S^8) ∨
    (8∣x+1 ∧ s%32=2 ∧ ∃ Z : ℕ, 0<Z ∧ 16∣Z ∧ Z∣V ∧ Z∣B ∧ Z∣(x+1)^2 ∧
      V+B=2*(x+1)^4+Z*((x+1)^2-1)^2 ∧ (4*Z-25)^19<V^2 ∧ (4*Z-25)^19<B^2) := by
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
  · obtain ⟨Z,z,e,p,q,g,i,a,b⟩ := t.bounds19 dx
    exact ⟨dx,mod32 (e.trans p),Z,z,e,p,q,g,i,a,b⟩
  obtain ⟨Z,z,e,q,p,g,i,b,a⟩ := t.bounds19 dx
  exact ⟨dx,mod32 (e.trans p),Z,z,e,p,q,g,(add_comm _ _).trans i,a,b⟩

theorem ninth_twenty {x y s : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (even : Even s) (cap : y+1∣(x+1)^9) :
    (¬ y∣x^10) ∧ (¬ y+2∣(x+2)^10) ∧ ¬(y∣x^20 ∧ y+2∣(x+2)^20) := by
  obtain ⟨V,mid⟩ := m
  obtain ⟨B,c⟩ := cap
  obtain ⟨h,eh⟩ := even
  have g : y-x=x*(x+1)*(x+2)*h := by rw [eh] at gap;linarith only [gap]
  rcases even_split19 hx lt same l mid r gap ⟨h,eh⟩ c with
    ⟨R,S,a,b,xs,co,v,_⟩|⟨_,_,Z,z,ze,_,_,_,sum,bound,_⟩
  · have high := dividing_start hx lt same l ⟨V,mid⟩ r
    exact Regular.jumps19 (by omega) lt l r a b co xs (by rw [mid,v]) g
  obtain ⟨U,l⟩ := l
  obtain ⟨W,r⟩ := r
  have low := Nat.le_of_dvd z ze
  have d := trace_divisor hx lt l r mid c g low sum
  have vp : 1<V := Nat.lt_of_mul_lt_mul_left (a:=x+1) (by rw [mul_one,←mid];omega)
  exact Regular.of_small_divisor19 hx vp l r mid d (by omega) bound

#print axioms even_split19
#print axioms ninth_twenty
end ErdosWoods.Three.Benelux.Shared
