import Three.BeneluxCenterCases

/-! # The divisor 4z−25 on the non-coprime branch -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Nine
open Vieta

private theorem growth {z : ℤ} (hz : 0<z) (n : ℕ) :
    0≤U z n ∧ z^n ≤ U z (n+1)-U z n := by
  induction n with
  | zero => simp [U]
  | succ n ih =>
    have p : 0≤U z (n+1) := by linarith only [ih.1,ih.2,pow_pos hz n]
    refine ⟨p,?_⟩
    rw [U.eq_3 z n,pow_succ]
    linarith only [mul_le_mul_of_nonneg_right ih.2 hz.le,ih.2,
      mul_nonneg hz.le ih.1,pow_pos hz n]

private theorem not_two {z R : ℕ} (hz : 0<z)
    (e : U z (2+1)-U z 2=(R:ℤ)^2) : False := by
  simp only [U] at e
  have id : z^2+3*z+1=R^2 := by zify;linarith only [e]
  rcases le_or_gt R (z+1) with a|a
  · nlinarith only [id,hz,Nat.pow_le_pow_left a 2]
  · nlinarith only [id,Nat.pow_le_pow_left (show z+2≤R by omega) 2,hz]

private theorem power {Z : ℕ} (hz : 16≤Z) (ev : 16∣Z) :
    (4*Z-25)^19 < (Z^13)^2 := by
  have p : 0<Z := by omega
  by_cases h : Z<64
  · rcases (show Z=16 ∨ Z=32 ∨ Z=48 by omega) with rfl|rfl|rfl <;> decide
  have a : 4^19<Z^7 := lt_of_lt_of_le (by decide : (4:ℕ)^19<64^7)
    (Nat.pow_le_pow_left (by omega:64≤Z) 7)
  calc
    _ ≤ (4*Z)^19 := Nat.pow_le_pow_left (Nat.sub_le _ _) 19
    _ < _ := by
      rw [mul_pow,←pow_mul,show 13*2=7+19 by decide,pow_add]
      exact Nat.mul_lt_mul_of_pos_right a (by positivity)

theorem Trace.strong_bounds {X V W : ℕ} (tr : Trace X V W) (eight : 8∣X) :
    ∃ Z : ℕ, 0<Z ∧ 16∣Z ∧ Z∣V ∧ Z∣W ∧ Z∣X^2 ∧
      V+W=2*X^4+Z*(X^2-1)^2 ∧ (4*Z-25)^19<V^2 ∧ (4*Z-25)^19<W^2 ∧
      Z^13≤V ∧ Z^13≤W := by
  obtain ⟨R,S,Z,B,n,r,rs,x,_,zp,ev,s,lt,id,v,w,idx,b,f⟩ := tr
  have large : 3≤n := by
    by_contra! h
    exact not_two zp (by rw [show n=2 by omega] at f;exact f)
  have pr : (X:ℤ)^2=Z*U Z (n+1)*(U Z (n+1)-U Z n) := by
    rw [f,b]
    have g : X^2=Z*B*R^2 := by rw [←s,x,mul_pow,mul_comm]
    exact_mod_cast g
  have ze : (16:ℕ)∣Z := by
    exact_mod_cast (even_trace (by omega) (by exact_mod_cast ev)
      (by exact_mod_cast eight) pr f).1
  have low := Nat.le_of_dvd zp ze
  have zx : Z∣X^2 := by
    rw [x,mul_pow,s]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have bal : Z*B^2=R^4+(X^2-1) := by
    have c : X^2=S^2*R^2 := by rw [x,mul_pow,mul_comm]
    have d : Z*B^2=S^2*B := by rw [s];ring
    rw [Nat.mul_sub] at id
    have xp : 1≤X^2 := by
      have : 0<X := by rw [x];exact Nat.mul_pos (by omega) (by omega)
      exact Nat.pow_pos this
    have sl := Nat.mul_le_mul_left (S^2) lt.le
    omega
  have sum : V+W=2*X^4+Z*(X^2-1)^2 := by
    have c : X^4=R^4*(Z*B)^2 := by rw [←s,x];ring
    generalize X^2-1=t at bal ⊢
    zify at bal v w c ⊢
    rw [v,w,c,show (t:ℤ)=Z*(B:ℤ)^2-R^4 by linarith only [bal]]
    ring
  have gr := (growth (z:=(Z:ℤ)) (by omega) n).2
  rw [f] at gr
  have z3 : Z^3 ≤ R^2 := (Nat.pow_le_pow_right zp large).trans (by exact_mod_cast gr)
  have l : Z^13≤V := by
    rw [v,show 13=1+3*4 by rfl,pow_add,pow_one,pow_mul,show 8=2*4 by rfl,pow_mul]
    exact Nat.mul_le_mul_left Z (Nat.pow_le_pow_left z3 4)
  have h : Z^13≤W := by
    rw [w,show 13=1+3*4 by rfl,pow_add,pow_one,pow_mul]
    exact Nat.mul_le_mul (by nlinarith only [Nat.pow_le_pow_right zp (by decide : 1≤3)])
      (Nat.pow_le_pow_left (z3.trans lt.le) 4)
  exact ⟨Z,zp,ze,by rw [v];exact dvd_mul_right _ _,
    by rw [w];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _,zx,sum,
    (power low ze).trans_le (Nat.pow_le_pow_left l 2),
    (power low ze).trans_le (Nat.pow_le_pow_left h 2),l,h⟩

theorem Trace.bounds19 {X V W : ℕ} (tr : Trace X V W) (eight : 8∣X) :
    ∃ Z : ℕ, 0<Z ∧ 16∣Z ∧ Z∣V ∧ Z∣W ∧ Z∣X^2 ∧
      V+W=2*X^4+Z*(X^2-1)^2 ∧ (4*Z-25)^19<V^2 ∧ (4*Z-25)^19<W^2 := by
  obtain ⟨Z,z,a,b,c,d,e,f,g,_,_⟩ := tr.strong_bounds eight
  exact ⟨Z,z,a,b,c,d,e,f,g⟩

#print axioms Trace.bounds19
end ErdosWoods.Three.Benelux.Dividing.Nine
