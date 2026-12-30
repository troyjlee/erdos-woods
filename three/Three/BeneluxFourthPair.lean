import Three.BeneluxFourthDescent

/-!
# The same parameter works for both complementary factors

Take D=X² and V W=D⁴. The parameter defined by A V=(2D+2−s)²
satisfies 4(V+W)=8D²+A(D−1)². In particular it is unaffected by
switching V and W. For odd s the two multipliers and A are all odd.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace ErdosWoods.Three.Benelux.Dividing.Nine

theorem pair_criterion {D V W s A : ℤ} (high : 1<D) (vp : 0<V)
    (prod : V*W=D^4) (v : 2*V=2+s*(D-1)) :
    (2*D+2-s)^2=A*V ↔ 4*(V+W)=8*D^2+A*(D-1)^2 := by
  have key : (2*D+2-s)*(D-1)=2*(D^2-V) := by linarith only [v]
  have id : ((2*D+2-s)^2-A*V)*(D-1)^2=V*(4*(V+W)-8*D^2-A*(D-1)^2) := by
    rw [sub_mul,←mul_pow,key]
    linear_combination -4*prod
  constructor
  · intro e
    rw [e,sub_self,zero_mul] at id
    linarith only [(mul_eq_zero.mp id.symm).resolve_left vp.ne']
  intro e
  rw [e] at id
  have z : ((2*D+2-s)^2-A*V)*(D-1)^2=0 := by linarith only [id]
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (pow_ne_zero _ (by omega)))

private theorem odd_parameters {D V W s t A : ℤ} (par : s%2=1) (prod : V*W=D^4)
    (v : 2*V=2+s*(D-1)) (e : (2*D+2-s)^2=A*V) (f : (2*D+2-t)^2=A*W) :
    A%2=1 ∧ t%2=1 := by
  have a : A%2=1 := by
    have u := congrArg (·%2) e
    rw [sq,Int.mul_emod,Int.mul_emod A V,show (2*D+2-s)%2=1 by omega] at u
    by_contra h
    rw [show A%2=0 by omega] at u
    simp at u
  have odd : D%2=1 := by
    have p : s*(D-1)%2=0 := by omega
    rw [Int.mul_emod,par,one_mul,Int.emod_emod] at p
    omega
  have w : W%2=1 := by
    have u := congrArg (·%2) prod
    have e : D^2%2=1 := by rw [sq,Int.mul_emod,odd];decide
    rw [show D^4=D^2*D^2 by ring,Int.mul_emod V W,Int.mul_emod (D^2) (D^2),e] at u
    by_contra h
    rw [show W%2=0 by omega] at u
    simp at u
  refine ⟨a,?_⟩
  have q := congrArg (·%2) f
  rw [sq,Int.mul_emod,Int.mul_emod A W,a,w] at q
  by_contra h
  rw [show (2*D+2-t)%2=0 by omega] at q
  contradiction

private theorem low_side {D V W s : ℤ} (high : 1<D) (vp : 0<V)
    (prod : V*W=D^4) (half : V≤W) (v : 2*V=2+s*(D-1)) :
    s≤2*D+2 := by
  have le : V≤D^2 := by
    by_contra! bad
    nlinarith only [prod,mul_le_mul_of_nonneg_left half vp.le,
      mul_lt_mul_of_pos_left bad (sq_pos_of_ne_zero (by omega : D≠0)),
      mul_lt_mul_of_pos_left bad vp]
  apply le_of_mul_le_mul_right _ (show 0<D-1 by omega)
  linarith only [v,le]

theorem odd_orientation {X V W s t A : ℤ} (high : 1000≤X) (vp : 0<V) (wp : 0<W)
    (lo : 74≤s) (tl : 74≤t) (par : s%2=1) (prod : V*W=(X^2)^4)
    (v : 2*V=2+s*(X^2-1)) (w : 2*W=2+t*(X^2-1))
    (ap : 0≤A) (e : (2*X^2+2-s)^2=A*V) :
    4*X^4 ≤ (A+8)*V ∧ A%2=1 ∧ ∃ u : ℤ, 74≤u ∧ u%2=1 ∧ u≤2*X^2+2 ∧
      A*(2+u*(X^2-1))=2*(2*X^2+2-u)^2 := by
  have h : 1<X^2 := by nlinarith only [high]
  have sum := (pair_criterion h vp prod v).mp e
  have pr := (mul_comm W V).trans prod
  have f := (pair_criterion h wp pr w).mpr (by rw [add_comm W];exact sum)
  obtain ⟨odd,other⟩ := odd_parameters par prod v e f
  constructor
  · have a : 4*W≤(A+8)*(X^2)^2 := by
      linarith only [sum,vp,mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by omega : 0≤X^2-1) (by omega : X^2-1≤X^2) 2) ap]
    apply le_of_mul_le_mul_right _ (show 0<X^4 by positivity)
    linarith only [prod,mul_le_mul_of_nonneg_left a vp.le]
  refine ⟨odd,?_⟩
  rcases le_total V W with p|p
  · refine ⟨s,lo,par,low_side h vp prod p v,?_⟩
    rw [←v,e];ring
  refine ⟨t,tl,other,low_side h wp pr p w,?_⟩
  rw [←w,f];ring

theorem odd_estimates {X V W s t A : ℤ} (high : 1000≤X) (vp : 0<V) (wp : 0<W)
    (lo : 74≤s) (tl : 74≤t) (par : s%2=1) (prod : V*W=(X^2)^4)
    (v : 2*V=2+s*(X^2-1)) (w : 2*W=2+t*(X^2-1))
    (ap : 0≤A) (e : (2*X^2+2-s)^2=A*V) :
    4*X^4 ≤ (A+8)*V ∧ (200≤A → A^7<16384*X^4) := by
  obtain ⟨bound,odd,u,ul,parity,sm,eq⟩ := odd_orientation high vp wp lo tl par prod v w ap e
  exact ⟨bound,fun up => odd_separation high ul up odd parity sm eq⟩

#print axioms odd_estimates
end ErdosWoods.Three.Benelux.Dividing.Nine
