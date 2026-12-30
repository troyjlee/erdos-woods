import Three.BeneluxTraceBounds

/-!
# The orbit index is not a multiple of eight

A double trace u² = 2v² − 1 cannot be followed by a square double
trace w² = 2u⁴ − 1 when v > 1. In fact that value would be strictly
between (2v|u|−1)² and (2v|u|)².
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta

private theorem adjacent_doubles {u v w : ℤ} (hv : 1<v)
    (a : 2*v^2-1=u^2) (b : 2*(u^2)^2-1=w^2) : False := by
  have up : 1 < |u| := by
    by_contra! h
    nlinarith only [h,hv,a,sq_abs u,abs_nonneg u]
  have gap : |u| < 2*v := by
    by_contra! h
    nlinarith only [sq_abs u,a,pow_le_pow_left₀ (by omega : 0≤2*v) h 2,sq_nonneg v]
  have eq : (2*v * |u|)^2-w^2=2 * |u|^2+1 := by
    rw [mul_pow (2*v),sq_abs]
    linear_combination 2*u^2*a + b
  rcases le_or_gt (2*v * |u|) |w| with h|h
  · nlinarith only [sq_abs w,eq,sq_nonneg |u|,pow_le_pow_left₀ (by positivity) h 2]
  have le : |w| ≤ 2*v * |u|-1 := by omega
  have d := mul_le_mul_of_nonneg_right (show |u|+1≤2*v by omega) (abs_nonneg u)
  nlinarith only [sq_abs w,eq,d,up,pow_le_pow_left₀ (abs_nonneg w) le 2]

/-- No positive multiple of 8 can occur even if all one assumes to be
square is z times the orbit term, with an arbitrary dyadic multiplier. -/
theorem no_eight {z X : ℤ} {m k : ℕ} (pos : 0<z) (even : 2∣z) (pm : 0<m)
    (sq : (2^k*z)*U z m = X^2) : ¬8∣m := by
  rintro ⟨r,e⟩
  obtain ⟨t,rfl⟩ := even
  have ht : 0<t := by omega
  have odd (a : ℕ) : halfTrace t (2*a)%2=1 := by rw [half_double];omega
  rw [show m=2*(2*(2*r)) by omega] at sq
  obtain ⟨⟨w,b⟩,⟨Y,c⟩⟩ := split_half ht (odd _) sq
  obtain ⟨⟨u,a⟩,_⟩ := split_half ht (odd _) c
  rw [half_double] at a
  rw [half_double,half_double,a] at b
  apply adjacent_doubles _ a b
  have hu : 0<U (2*t) r := by
    have g := U.growth (z:=2*t) (by omega) (r-1)
    rw [show r-1+1=r by omega] at g
    have p := (half_positive ht r).1
    omega
  have p := (half_positive ht r).2
  have q : 0<t*(t+2)*U (2*t) r^2 := by positivity
  nlinarith only [half_pell t r,p,q]

theorem orbit_no_eight {z X b : ℤ} {n : ℕ} (pos : 0<z) (even : 2∣z) (dx : 8∣X)
    (eq : X^2=z*U z (n+1)*(U z (n+1)-U z n))
    (sq : U z (n+1)-U z n = b^2) : ¬8∣n+1 := by
  obtain ⟨⟨Y,h⟩,_⟩ := orbit_chain pos even dx eq sq (j:=0) (r:=n+1) (by simp)
  exact no_eight pos even (by omega) h

#print axioms no_eight
#print axioms orbit_no_eight
end ErdosWoods.Three.Benelux.Vieta

namespace ErdosWoods.Three.Benelux.Dividing.Nine
open Vieta

theorem Trace.indices {X V W : ℕ} (tr : Trace X V W) (eight : 8∣X) :
    ∃ Z n : ℕ, 0<Z ∧ 16∣Z ∧ Z∣V ∧ Z∣W ∧ Z∣X^2 ∧
      V+W=2*X^4+Z*(X^2-1)^2 ∧
      26≤n ∧ ¬8∣n+1 ∧ IsSquare (Z*(n+1)) ∧
      IsSquare (V*(n+1)) ∧ IsSquare (W*(n+1)) ∧
      (X:ℤ)^2=Z*U Z (n+1)*(U Z (n+1)-U Z n) ∧
      Z^(1+4*n)≤V ∧ Z^(1+4*n)≤W := by
  obtain ⟨Z,n,z,e,p,q,g,i,d,a,b,c,pr,w⟩ := tr.index eight
  obtain ⟨_,_,R,_,_,_,_,_,_,f,_⟩ := trace_squares (by omega) (by omega) pr
  exact ⟨Z,n,z,e,p,q,g,i,d,orbit_no_eight (by omega) (by omega) (by exact_mod_cast eight)
    pr f,a,b,c,pr,w⟩

#print axioms Trace.indices
end ErdosWoods.Three.Benelux.Dividing.Nine
