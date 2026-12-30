import Three.BeneluxDividingMixed

/-! # Bounding the sum of the two complementary center quotients -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace ErdosWoods.Three.Benelux.Dividing.Nine
open Shared

private theorem fifth_bound {X V W Z : ℕ} (xp : 0<X)
    (e : V+W=2*X^4+Z*(X^2-1)^2) (z : 4*(Z+2)^5<X^2) :
    4*(V+W)^5<X^22 := by
  have cmp : V+W≤(Z+2)*X^4 := by
    have := Nat.mul_le_mul_left Z (Nat.pow_le_pow_left (Nat.sub_le (X^2) 1) 2)
    linarith only [e,this]
  linarith only [Nat.pow_le_pow_left cmp 5,
    Nat.mul_lt_mul_of_pos_right z (show 0<X^20 by positivity)]

private theorem trace_fifth {X V W : ℕ} (xp : 0<X)
    (tr : Trace X V W) (eight : 8∣X) (prod : V*W=X^8) :
    4*(V+W)^5<X^22 := by
  obtain ⟨Z,z,d,_,_,_,e,_,_,a,b⟩ := tr.strong_bounds eight
  have low := Nat.le_of_dvd z d
  have cmp : Z^6≤X^2 := by
    have k : Z^26≤X^8 := by linarith only [prod,Nat.mul_le_mul a b]
    by_contra! bad
    linarith only [k,Nat.pow_lt_pow_left bad (by decide : 4≠0),
      Nat.pow_le_pow_right z (by decide : 24≤26)]
  apply fifth_bound xp e
  apply lt_of_lt_of_le _ cmp
  have p := Nat.pow_le_pow_left (show 8*(Z+2)≤9*Z by omega) 5
  linarith only [p,Nat.mul_le_mul_right (Z^5) low,pow_pos z 5]

private theorem regular_fifth {X R S : ℕ} {t : ℤ} (high : 1000≤X)
    (hr : 1<R) (hs : 1<S) (cop : R.Coprime S) (ex : X=R*S)
    (eq : (R:ℤ)^4-S^4=t*((R:ℤ)^2*S^2-1)) :
    4*(R^8+S^8)^5<X^22 := by
  have xp : 0<X := by omega
  have sq : R^8+S^8=2*X^4+t.natAbs^2*(X^2-1)^2 := by
    have p : 1≤X^2 := by nlinarith
    zify [p]
    rw [ex]
    push_cast
    have t2 : |t|^2=t^2 := sq_abs _
    rw [t2]
    linarith only [congrArg (fun a : ℤ => a^2) eq]
  apply fifth_bound xp sq
  by_cases sm : t.natAbs<4
  · have u : t.natAbs^2+2≤11 := by have := Nat.pow_le_pow_left (show t.natAbs≤3 by omega) 2; omega
    linarith only [Nat.pow_le_pow_left u 5,Nat.pow_le_pow_left high 2]
  have a : t.natAbs^15<X^2 := by
    rw [ex,mul_pow,show 15=8+7 by rfl,pow_add]
    rcases le_total 0 t with pos|neg
    · have e : (R^2)^2+t.natAbs=(S^2)^2+t.natAbs*(R^2)*(S^2) := by
        zify;rw [abs_of_nonneg pos];linarith only [eq]
      obtain ⟨a,b⟩ := Regular.fifteenth hs (by omega) cop e
      exact Nat.mul_lt_mul_of_lt_of_le b a.le (by omega)
    have e : (S^2)^2+t.natAbs=(R^2)^2+t.natAbs*(S^2)*(R^2) := by
      zify;rw [abs_of_nonpos neg];linarith only [eq]
    obtain ⟨a,b⟩ := Regular.fifteenth hr (by omega) cop.symm e
    rw [mul_comm (R^2)]
    exact Nat.mul_lt_mul_of_lt_of_le b a.le (by omega)
  have lb : 4≤t.natAbs := by omega
  have p := Nat.pow_le_pow_left (show t.natAbs^2+2≤2*t.natAbs^2 by nlinarith) 5
  linarith only [p,a,Nat.mul_le_mul_right (t.natAbs^10) (Nat.pow_le_pow_left lb 5),
    Nat.zero_le (t.natAbs^10)]

private theorem odd_fifth {X V W s t A : ℤ} (high : 1000≤X) (vp : 0<V) (wp : 0<W)
    (lo : 74≤s) (tl : 74≤t) (par : s%2=1) (prod : V*W=(X^2)^4)
    (v : 2*V=2+s*(X^2-1)) (w : 2*W=2+t*(X^2-1))
    (ap : 129≤A) (res : A%8=1) (e : (2*X^2+2-s)^2=A*V) :
    4*(V+W)^5<X^22 := by
  have ht := (odd_heights high vp wp lo tl par prod v w ap res e).1
  have xp : 1<X^2 := by nlinarith only [high]
  have pos : 0<A := by omega
  have sum := (pair_criterion xp vp prod v).mp e
  have lim : (A+8)^5<256*X^2 := by
    have p := pow_le_pow_left₀ (by positivity) (show 16*(A+8)≤17*A by omega) 5
    linarith only [p,ht,sq_nonneg X]
  have cmp : 4*(V+W)≤(A+8)*X^4 := by
    have u := pow_le_pow_left₀ (by omega : 0≤X^2-1) (by omega : X^2-1≤X^2) 2
    linarith only [sum,mul_le_mul_of_nonneg_left u pos.le]
  have x : 0<X := by omega
  linarith only [pow_le_pow_left₀ (by positivity) cmp 5,
    mul_lt_mul_of_pos_right lim (show 0<X^20 by positivity)]

theorem quotient_fifth {x y s V B t : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (mid : y+1=(x+1)*V) (r : x+2∣y+2)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (cap : (x+1)^9=(y+1)*B)
    (high : 1000≤x+1) (lo : 74≤s) (prod : V*B=(x+1)^8)
    (v : 2*V=2+s*((x+1)^2-1)) (tl : 74≤t) (w : 2*B=2+t*((x+1)^2-1)) :
    4*(V+B)^5<(x+1)^22 := by
  rcases Nat.even_or_odd s with even|odd
  · have h : (∃ R S : ℕ, 1<R ∧ 1<S ∧ x+1=R*S ∧ R.Coprime S ∧ V=R^8 ∧ B=S^8) ∨
        4*(V+B)^5<(x+1)^22 := by
      rcases even_factors hx lt same l mid r gap even cap with
        ⟨R,S,rp,rs,xs,co,u,b⟩|⟨R,S,rp,rs,xs,co,b,u⟩|⟨dx,k|k⟩
      · exact .inl ⟨R,S,rp,by omega,xs,co,u,b⟩
      · exact .inl ⟨S,R,by omega,rp,xs.trans (mul_comm _ _),co.symm,u,b⟩
      · exact .inr (trace_fifth (by omega) k dx prod)
      right
      rw [add_comm V]
      exact trace_fifth (by omega) k dx ((mul_comm _ _).trans prod)
    rcases h with ⟨R,S,a,b,xs,co,u,z⟩|h
    · obtain ⟨U,hU⟩ := l
      obtain ⟨W,hW⟩ := r
      obtain ⟨j,ej⟩ := even
      have g : y-x=x*(x+1)*(x+2)*j := by rw [ej] at gap;linarith only [gap]
      obtain ⟨k,eq,_⟩ := Regular.triple hx hU hW xs (by rw [mid,u]) g lt
      rw [u,z]
      apply regular_fifth (t:=k) high a b co xs
      have id : (x:ℤ)+1=R*(S:ℤ) := by exact_mod_cast xs
      rw [←mul_pow,←id,show ((x:ℤ)+1)^2-1=x*((x:ℤ)+2) by ring]
      exact eq
    exact h
  have par := Nat.odd_iff.mp odd
  have vp : 0<V := by omega
  have bp : 0<B := by omega
  have xp : 1<(x+1)^2 := by nlinarith
  have pr : (V:ℤ)*B=(((x:ℤ)+1)^2)^4 := by rw [←pow_mul];exact_mod_cast prod
  zify [xp.le] at v w
  obtain ⟨A,_,k⟩ := first (by omega) v pr
  have e : (2*((x:ℤ)+1)^2+2-s)^2=A*V := by rw [←v] at k;linarith only [k]
  have a := odd_lower hx lt same l mid r gap par e
  obtain ⟨U,hU⟩ := l
  obtain ⟨W,hW⟩ := r
  have res := (divisor_data hx lt same hU mid hW gap par e).1
  exact_mod_cast odd_fifth (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) pr v w a res e

#print axioms quotient_fifth
end ErdosWoods.Three.Benelux.Dividing.Nine

namespace ErdosWoods.Three.Benelux.Dividing

private theorem from_sum {X V B s : ℕ} (xp : 0<X) (sp : 74≤s) (prod : V*B=X^8)
    (v : 2*V=2+s*(X^2-1)) (sum : 4*(V+B)^5<X^22) :
    128*X^8<s^5 ∧ 4*X^23<(X*V)^5 ∧ 4*(X*V)^5<X^27 := by
  have a := (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.le_add_left B V) 5)).trans_lt sum
  have b := (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.le_add_right V B) 5)).trans_lt sum
  have vp : 0<V := by omega
  have low : 4*X^18<V^5 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (X^22))
    linarith only [Nat.mul_lt_mul_of_pos_right a (show 0<V^5 by positivity),
      congrArg (fun u : ℕ => u^5) prod]
  have z : 2*V≤s*X^2 := by
    have u := congrArg (fun k : ℕ => s*k) (Nat.sub_add_cancel (show 1≤X^2 from Nat.pow_pos xp))
    linarith only [v,sp,u]
  refine ⟨?_,?_,?_⟩
  · apply lt_of_mul_lt_mul_left _ (Nat.zero_le (X^10))
    linarith only [Nat.pow_le_pow_left z 5,low]
  · linarith only [Nat.mul_lt_mul_of_pos_left low (show 0<X^5 by positivity)]
  · linarith only [Nat.mul_lt_mul_of_pos_left b (show 0<X^5 by positivity)]

theorem sharp_window {x y s : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (cap : y+1 ∣ (x+1)^9) :
    128*(x+1)^8 < s^5 ∧ 4*(x+1)^23 < (y+1)^5 ∧ 4*(y+1)^5 < (x+1)^27 := by
  obtain ⟨high,lo,V,B,t,mid,c,prod,v,tl,w⟩ := center_factors hx lt same l m r gap cap
  have sum := Nine.quotient_fifth hx lt same l mid r gap c high lo prod v tl w
  rw [mid]
  exact from_sum (by omega) lo prod v sum

#print axioms sharp_window
end ErdosWoods.Three.Benelux.Dividing
