import Three.BeneluxCenterTrace

/-!
# A classification of complementary factors at an even multiplier

Here V<W are the two complementary factors of X⁸. The regular
branch gives a pair of eighth powers. On the orbit from zero there
is an extra factor z shared by both, with z even and z dividing X².
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Nine
open Vieta

def Split (X V W : ℕ) : Prop :=
  ∃ R S : ℕ, 1<R ∧ R<S ∧ X=R*S ∧ R.Coprime S ∧ V=R^8 ∧ W=S^8

def Trace (X V W : ℕ) : Prop :=
  ∃ R S Z B n : ℕ, 1<R ∧ R<S ∧ X=R*S ∧ R.Coprime S ∧
    0<Z ∧ 2∣Z ∧ S^2=Z*B ∧ R^2<B ∧ R^4=1+S^2*(B-R^2) ∧
    V=Z*R^8 ∧ W=Z^3*B^4 ∧ 2≤n ∧ U Z (n+1)=B ∧ U Z (n+1)-U Z n=(R:ℤ)^2

private theorem on_trace {X V W n : ℕ} {z : ℤ}
    (vp : 1<V) (prod : V*W=X^8) (hz : 0<z) (hn : 0<n)
    (e : (X:ℤ)^2=z*U z (n+1)*(U z (n+1)-U z n))
    (val : (V:ℤ)=z*(U z (n+1)-U z n)^4) : Trace X V W := by
  obtain ⟨idx,ev,R,S,B,x,co,r,rs,f,b,ss,lt,pell⟩ := trace_squares hz hn e
  let Z := z.toNat
  have zz : (Z:ℤ)=z := by unfold Z;omega
  have sp : S^2=Z*B := by rw [←zz] at ss; exact_mod_cast ss
  rw [f,←pow_mul,←zz] at val
  have v : V=Z*R^8 := by exact_mod_cast val
  refine ⟨R,S,Z,B,n,r,rs,x,co,by omega,by omega,sp,lt,pell,v,?_,idx,?_,?_⟩
  · apply Nat.eq_of_mul_eq_mul_left (show 0<V by omega)
    rw [prod,x,mul_pow,show S^8=(S^2)^4 by ring,sp,v]
    ring
  · rw [zz,b]
  · rw [zz,f]

theorem classify {X V W : ℕ} {h : ℤ} (xp : 1<X) (vp : 1<V)
    (lt : V<W) (prod : V*W=X^8) (nv : ¬X ∣ V) (v : (V:ℤ)=1+h*((X:ℤ)^2-1)) :
    Split X V W ∨ Trace X V W := by
  have small : V<X^4 := by
    by_contra! big
    have a := Nat.mul_lt_mul_of_pos_left lt (show 0<V by omega)
    nlinarith only [a,prod,Nat.pow_le_pow_left big 2]
  let D := (X:ℤ)^2
  have high : 1<D := by dsimp [D];nlinarith only [show 1<(X:ℤ) by omega]
  have n : N D (1-h)=V := by unfold N D;rw [v];ring
  have one : 1<h := by
    by_contra! bad
    rcases bad.eq_or_lt with e|l
    · rw [e,one_mul,add_comm,sub_add_cancel] at v
      exact nv (by rw [show V=X^2 by exact_mod_cast v];exact dvd_pow_self _ (by decide))
    · have a := mul_nonpos_of_nonpos_of_nonneg (show h≤0 by omega) (show 0≤D-1 by omega)
      change (V:ℤ)=1+h*(D-1) at v
      omega
  have big : -(1-h)<D := by
    by_contra! bad
    have a := mul_le_mul_of_nonneg_right (show D+1≤h by omega) (show 0≤D-1 by omega)
    have sm : (V:ℤ)<D^2 := by unfold D;rw [←pow_mul];exact_mod_cast small
    change (V:ℤ)=1+h*(D-1) at v
    linarith only [sm,a,v]
  have pr : (V:ℤ)*W=D^4 := by unfold D;rw [←pow_mul];exact_mod_cast prod
  obtain ⟨z,eq⟩ := conic_parameter v pr
  have hz : 0<z := pos_of_mul_pos_left
    (eq ▸ sq_pos_of_pos (show 0<D+(1-h) by omega)) (by omega : 0≤(V:ℤ))
  have law : Law z D (1-h) := by unfold Law;rw [n];exact eq
  rcases ordered_shape hz (by omega) big law with reg|⟨i,hi,e,o⟩
  · obtain ⟨R,S,x,co,r,s⟩ := regular_split (by omega) prod reg n
    have rp : 1<R := by
      by_contra! le
      have := Nat.pow_le_pow_left le 8
      omega
    have rs : R<S := by
      by_contra! le
      have := Nat.pow_le_pow_left le 8
      omega
    exact .inl ⟨R,S,rp,rs,x,co,r,s⟩
  exact .inr (on_trace vp prod hz hi e (n.symm.trans o))

#print axioms classify
end ErdosWoods.Three.Benelux.Dividing.Nine
