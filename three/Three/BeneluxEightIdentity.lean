import Three.BeneluxEightZero

/-!
# A fourth-degree factorization at a square

If V divides X⁷ then X⁸/V is a multiple of X. After extracting the
congruences of V and its complement modulo X²−1, write the resulting
parameters as u+2 and Xv+2. The two remainders A,b and the indices j,k
below are all integers.
-/

set_option autoImplicit false
set_option maxHeartbeats 1650000
namespace ErdosWoods.Three.Benelux.Dividing.Eight

private theorem bounds {X u v A : ℤ} (high : 1000≤X) (up : 72≤u)
    (vp : 0<v) (neq : u≠2*X^2)
    (sum : A*(X^2-1)=2*(u+X*v)-8*X^2)
    (prod : u*v=X*(4*X^2-A)) : 0<A ∧ 8*A<X^2 := by
  have T : 0<X^2-1 := by nlinarith only [high]
  have id : 2*(u-2*X^2)^2=A*((X^2-1)*u+2*X^2) := by
    linarith only [congrArg (fun z : ℤ => z*u) sum,congrArg (fun z : ℤ => z*(2*X)) prod]
  have ap : 0<A := by
    apply pos_of_mul_pos_left _ (show 0≤(X^2-1)*u+2*X^2 by positivity)
    rw [←id]
    exact mul_pos (by decide) (sq_pos_of_ne_zero (sub_ne_zero.mpr neq))
  refine ⟨ap,?_⟩
  have h : 1000≤X*v := by nlinarith only [high,show 1≤v by omega]
  have w : 66*(u+X*v)≤X*u*v := by
    linarith only [mul_le_mul_of_nonneg_left up (show 0≤X*v by omega),
      mul_le_mul_of_nonneg_left h (show 0≤u by omega),
      mul_pos (show 0<u by omega) (show 0<X*v by omega)]
  apply lt_of_mul_lt_mul_right _ T.le
  linarith only [w,congrArg (fun z : ℤ => z*X) prod,sum,
    mul_pos ap (sq_pos_of_pos (show 0<X by omega)),sq_nonneg (X^2),sq_nonneg X]

theorem obstruction {X u v : ℤ} (high : 1000≤X) (up : 72≤u)
    (vp : 0<v) (neq : u≠2*X^2)
    (eq : (u*(X^2-1)+2*X^2)*(X*v*(X^2-1)+2*X^2)=4*X^8) : False := by
  have xp : 0<X := by omega
  have T : 0<X^2-1 := by nlinarith only [high]
  have balance : u*v*(X^2-1)+2*X*(u+X*v)=4*X^3*(X^2+1) := by
    apply mul_left_cancel₀ (show X*(X^2-1) ≠ 0 by positivity)
    linarith only [eq]
  let A := 4*X^2-(u*v*X+2*(u+X*v)-4*X^2*(X^2+1))
  have prod : u*v=X*(4*X^2-A) := by dsimp [A];linarith only [balance]
  have sum : A*(X^2-1)=2*(u+X*v)-8*X^2 := by
    apply mul_left_cancel₀ xp.ne'
    linarith only [balance,congrArg (fun z : ℤ => z*(X^2-1)) prod]
  obtain ⟨ap,cap⟩ := bounds high up vp neq sum prod
  let r := (A+8)*X-2*v
  let b := (A+8)*u+2*A-8*X^2-8
  have rx : r*X=2*u+A := by dsimp [r];linarith only [sum]
  have rp : 0<r := pos_of_mul_pos_left (by rw [rx];omega : 0<r*X) xp.le
  have ru : r*u=X*(b+8) := by dsimp [r,b];linarith only [prod]
  have bt : b*(X^2-1)=2*(u-2)^2-2*A := by
    dsimp [b]
    linarith only [congrArg (fun z : ℤ => z*u) sum,congrArg (fun z : ℤ => z*X) prod]
  have bp : 0<b := by
    by_contra! h
    rcases h.eq_or_lt with z|z
    · have e : A=(u-2)^2 := by rw [z,zero_mul] at bt;omega
      apply zero_case high up
      linarith only [congrArg (fun z : ℤ => z*u) rx,congrArg (fun z : ℤ => z*X) ru,
        congrArg (fun z : ℤ => z*u) e,congrArg (fun z : ℤ => z*X^2) z]
    linarith only [bt,mul_le_mul_of_nonneg_right (show b≤-1 by omega) T.le,
      cap,ap,sq_nonneg (u-2)]
  let j := r^2-16-2*b
  let k := A*(A+8)-j
  have jr : A*r=j*X := by
    dsimp [j]
    linarith only [ru,congrArg (fun z : ℤ => z*r) rx]
  have jx : 0<j := pos_of_mul_pos_left (by rw [←jr];positivity : 0<j*X) xp.le
  have kv : k*X=2*A*v := by
    dsimp [k]
    rw [sub_mul,←jr]
    dsimp [r]; ring
  have kx : 0<k := pos_of_mul_pos_left (by rw [kv];positivity : 0<k*X) xp.le
  have rv : 2*r*v=16*X^2-4*A+k := by
    apply mul_left_cancel₀ xp.ne'
    linarith only [congrArg (fun z : ℤ => z*(2*v)) rx,kv,prod]
  apply descent high ap cap jx kx bp (by dsimp [k];ring) jr (by dsimp [j];ring)
  have both := congrArg₂ (fun x y : ℤ => x*y) jr.symm kv
  linarith only [both,congrArg (fun z : ℤ => z*A^2) rv]

#print axioms obstruction
end ErdosWoods.Three.Benelux.Dividing.Eight
