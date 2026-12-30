import Three.BeneluxRegularSorted

/-! # Uniform comparison of the centers for even gap multiplier

On a regular orbit the last ratio bounds every coordinate from below.
On a trace orbit the trace coefficient is small relative to both factors.
Both yield the same comparison of the complementary factors. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ErdosWoods.Three.Benelux.Regular
open Dividing.Nine

private theorem close {R S : ℕ} (rp : 1<R) (lt : S<R) (h : R^33<S^34) :
    (R^8)^33<(S^8)^34 ∧ (S^8)^33<(R^8)^34 := by
  have g : S^33<R^34 := (Nat.pow_lt_pow_left lt (by decide : 33≠0)).trans_le
    (Nat.pow_le_pow_right (by omega) (by decide))
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_mul,mul_comm 8 33,mul_comm 8 34,
    pow_mul,pow_mul,pow_mul,pow_mul]
  exact ⟨Nat.pow_lt_pow_left h (by decide),Nat.pow_lt_pow_left g (by decide)⟩

theorem regular_close {x y R S s : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (r : x+2∣y+2) (ex : x+1=R*S) (cop : R.Coprime S)
    (rp : 1<R) (sp : 1<S) (mid : y+1=(x+1)*R^8)
    (gap : y-x=x*(x+1)*(x+2)*s) :
    (R^8)^33<(S^8)^34 ∧ (S^8)^33<(R^8)^34 := by
  obtain ⟨U,left⟩ := l
  obtain ⟨W,right⟩ := r
  obtain ⟨t,eq,_⟩ := triple hx left right ex mid gap lt
  obtain ⟨a,k,ap,kp,_,p⟩ := regular_orbit hx lt same ⟨U,left⟩ ⟨W,right⟩ ex cop rp sp mid gap eq
  have tp : 0<t.natAbs := by
    by_contra! q
    rw [show t=0 by omega,zero_mul,sub_eq_zero] at eq
    have e := Nat.pow_left_inj (by decide : 4≠0) |>.mp (by exact_mod_cast eq : R^4=S^4)
    rw [e,Nat.coprime_self] at cop
    omega
  rcases p with ⟨b,g⟩|⟨b,g⟩
  · obtain ⟨u,w⟩ := orbit_balance (j:=33) tp rp sp g ap b (by omega) (by omega)
    exact close rp u w
  obtain ⟨u,w⟩ := orbit_balance (j:=33) tp sp rp g ap b (by omega) (by omega)
  exact (close sp u w).symm

private theorem trace_ineq {A B Z X : ℕ} (z : 16≤Z) (e : A*B=X^8)
    (sum : A+B=2*X^4+Z*(X^2-1)^2) (lo : Z^105≤B) (ap : 0<A) :
    A^33<B^34 := by
  have zp : 0<Z := by omega
  have big : (Z+2)^(2*33)<B := by
    apply lt_of_lt_of_le _ lo
    rw [pow_mul]
    calc
      _ ≤ (Z^3)^33 := Nat.pow_le_pow_left (by
        nlinarith only [Nat.mul_le_mul_right (Z^2) z,z,sq_nonneg (Z-1:ℤ)]) _
      _ < _ := by rw [←pow_mul];exact Nat.pow_lt_pow_right (by omega) (by decide)
  have b : A≤(Z+2)^2*B := by
    have u : A≤(Z+2)*X^4 := by
      have v := Nat.mul_le_mul_left Z (Nat.pow_le_pow_left (Nat.sub_le (X^2) 1) 2)
      linarith only [v,sum,Nat.zero_le B]
    apply Nat.le_of_mul_le_mul_right _ ap
    have v := Nat.pow_le_pow_left u 2
    rw [mul_pow,←pow_mul,show 4*2=8 by decide,←e,pow_two A] at v
    convert v using 1;ring
  calc
    _ ≤ ((Z+2)^2*B)^33 := Nat.pow_le_pow_left b 33
    _ < _ := by
      rw [mul_pow,←pow_mul,pow_succ' B 33]
      exact Nat.mul_lt_mul_of_pos_right big (Nat.pow_pos (by omega))

theorem trace_close {X A B : ℕ} (tr : Trace X A B) (eight : 8∣X)
    (e : A*B=X^8) :
    A^33<B^34 ∧ B^33<A^34 := by
  obtain ⟨Z,p,q,_,_,_,h,_,_,a,b⟩ := tr.bounds157 eight
  have l := Nat.le_of_dvd p q
  exact ⟨trace_ineq l e h b ((Nat.pow_pos p).trans_le a),
    trace_ineq l ((mul_comm _ _).trans e) ((add_comm _ _).trans h) a ((Nat.pow_pos p).trans_le b)⟩

theorem center_compare {X Y A B : ℕ} (xp : 0<X) (e : A*B=X^8)
    (mid : Y=X*A) (h : A^33<B^34 ∧ B^33<A^34) :
    X^331<Y^67 ∧ Y^67<X^339 := by
  have ap : 0<A := Nat.pos_of_mul_pos_right (e ▸ (by positivity : 0<X^8))
  have l : X^264<A^67 := by
    rw [show 264=8*33 by decide,pow_mul,←e,mul_pow,show 67=33+34 by decide,pow_add]
    exact Nat.mul_lt_mul_of_pos_left h.2 (by positivity)
  have u : A^67<X^272 := by
    rw [show 272=8*34 by decide,pow_mul,←e,mul_pow,show 67=34+33 by decide,pow_add]
    exact Nat.mul_lt_mul_of_pos_left h.1 (by positivity)
  rw [mid,mul_pow,show 331=67+264 by decide,show 339=67+272 by decide,pow_add,pow_add]
  exact ⟨Nat.mul_lt_mul_of_pos_left l (by positivity),Nat.mul_lt_mul_of_pos_left u (by positivity)⟩

#print axioms regular_close
#print axioms trace_close
end ErdosWoods.Three.Benelux.Regular

namespace ErdosWoods.Three.Benelux.Shared
open Dividing.Nine

theorem even_multiplier_window {x y s : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) (cap : y+1∣(x+1)^9)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (os : s%2=0) :
    2^67*(x+1)^130<s^67 ∧ (x+1)^331<(y+1)^67 ∧ (y+1)^67<(x+1)^339 := by
  obtain ⟨_,_,V,B,_,mid,c,e,_⟩ := Dividing.center_factors hx lt same l m r gap cap
  obtain ⟨u,eh⟩ := Nat.even_iff.mpr os
  have g : y-x=x*(x+1)*(x+2)*u := by rw [eh] at gap;linarith only [gap]
  have h : V^33<B^34 ∧ B^33<V^34 := by
    rcases even_factors hx lt same l mid r gap ⟨u,eh⟩ c with
      ⟨R,S,rp,rs,xs,co,v,w⟩|⟨R,S,rp,rs,xs,co,w,v⟩|⟨dx,tr⟩
    · rw [v,w]
      exact Regular.regular_close hx lt same l r xs co rp (by omega) (by rw [mid,v]) g
    · rw [v,w]
      exact Regular.regular_close hx lt same l r (xs.trans (mul_comm _ _)) co.symm
        (by omega) rp (by rw [mid,v]) g
    rcases tr with t|t
    · exact Regular.trace_close t dx e
    exact (Regular.trace_close t dx ((mul_comm _ _).trans e)).symm
  have est := Regular.center_compare (by omega : 0<x+1) e mid h
  refine ⟨?_,est⟩
  have g0 : y+1=(x+1)+x*(x+1)*(x+2)*u := by omega
  have up : 1≤u := by
    by_contra! h
    rw [show u=0 by omega,mul_zero] at g
    omega
  have u1 : 2*(y+1) ≤ s*(x+1)^3 := by
    rw [eh]
    linarith only [g0,Nat.mul_le_mul_left (x+1) up]
  have q := (Nat.mul_lt_mul_of_pos_left est.1 (by positivity : 0<(2:ℕ)^67))
  rw [←mul_pow] at q
  have f := q.trans_le (Nat.pow_le_pow_left u1 67)
  rw [mul_pow,←pow_mul,show 331=130+3*67 by decide,pow_add (x+1),←mul_assoc] at f
  exact Nat.lt_of_mul_lt_mul_right f

#print axioms even_multiplier_window
end ErdosWoods.Three.Benelux.Shared
