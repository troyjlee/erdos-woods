import Three.BeneluxNineSecond

/-! # A height inequality for any eighth-power divisor in the center progression -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Dividing.Nine

theorem first {D V W s : ℤ} (vp : 0<V)
    (v : 2*V=2+s*(D-1)) (prod : V*W=D^4) :
    ∃ A : ℤ, 0≤A ∧ A*(2+s*(D-1))=2*(2*D+2-s)^2 := by
  let A := 4*(D+1)^2*V-4*(D+1)*s*D^2+s^2*W
  have e : 2*D+2-s=2*(D+1)*V-s*D^2 := by
    linarith only [congrArg (fun u : ℤ => (D+1)*u) v]
  have id : A*V=(2*D+2-s)^2 := by
    unfold A
    rw [e]
    linear_combination s^2*prod
  have ap : 0≤A := nonneg_of_mul_nonneg_left (id ▸ sq_nonneg _) vp
  exact ⟨A,ap,by rw [←v,←id];ring⟩

theorem remainders {X A s : ℤ} (high : 1000≤X) (lo : 74≤s) (ap : 0≤A)
    (eq : A*(2+s*(X^2-1))=2*(2*X^2+2-s)^2) :
    ∃ b c : ℤ, 0<b ∧ 0<c ∧ s<b^2 ∧ (A+8)*s-b-24=X^2*8 ∧
      b*(X^2-1)=2*(s-4)^2-2*A ∧ c=(A+8)*b-16*s+128 := by
  have pos : 0<X := by omega
  have sp : 0<s := by omega
  have T : 0<X^2-1 := by nlinarith only [high]
  let b := (A+8)*s-8*X^2-24
  have h : (A+8)*s-b-24=X^2*8 := by unfold b;ring
  have bal : b*(X^2-1)=2*(s-4)^2-2*A := by unfold b;linarith only [eq]
  have bp : 0<b := by
    by_contra! n
    rcases n.eq_or_lt with z|n
    · have a : A=(s-4)^2 := by rw [z,zero_mul] at bal;omega
      rw [a,z] at h
      apply Eight.zero_case high (by omega : 72≤s-2)
      linarith only [h]
    have lim : X^2-1≤2*A := by
      linarith only [bal,sq_nonneg (s-4),
        mul_le_mul_of_nonneg_right (show b≤-1 by omega) T.le]
    linarith only [h,n,lim,lo,ap,mul_le_mul_of_nonneg_left lo ap]
  obtain ⟨small,cp⟩ := third_positive pos bp lo h bal
  exact ⟨b,_,bp,cp,small,h,bal,rfl⟩

private theorem lower {X A s : ℤ} (high : 1000≤X) (lo : 74≤s) (ap : 0≤A)
    (eq : A*(2+s*(X^2-1))=2*(2*X^2+2-s)^2) : X^4<4*s^3 := by
  have pos : 0<X := by omega
  have sp : 0<s := by omega
  have T : 0<X^2-1 := by nlinarith only [high]
  obtain ⟨b,_,bp,_,sb,_,bal,_⟩ := remainders high lo ap eq
  by_cases sm : X^2≤s
  · linarith only [pow_le_pow_left₀ (sq_nonneg X) sm 2,
      mul_le_mul_of_nonneg_right lo (sq_nonneg s),sq_pos_of_pos sp]
  have lt : b<2*s := by
    apply lt_of_mul_lt_mul_right _ T.le
    linarith only [bal,ap,lo,mul_le_mul_of_nonneg_left (le_of_not_ge sm) sp.le]
  have cap : b*X^2<2*s^2 := by linarith only [bal,ap,lo,lt]
  apply lt_of_mul_lt_mul_left _ sp.le
  linarith only [mul_lt_mul_of_pos_right sb (show 0<X^4 by positivity),
    pow_le_pow_left₀ (by positivity : 0≤b*X^2) cap.le 2]

theorem height {X V s : ℕ} (high : 1000≤X) (lo : 74≤s)
    (v : 2*V=2+s*(X^2-1)) (dv : V ∣ X^8) : X^4<4*s^3 := by
  obtain ⟨W,pr⟩ := dv
  have vp : 0<V := by omega
  zify [show 1≤X^2 by nlinarith] at v
  have prod : (V:ℤ)*W=((X:ℤ)^2)^4 := by rw [←pow_mul];exact_mod_cast pr.symm
  obtain ⟨A,ap,e⟩ := first (by omega) v prod
  exact_mod_cast lower (by omega) (by omega) ap e

#print axioms height
end ErdosWoods.Three.Benelux.Dividing.Nine
