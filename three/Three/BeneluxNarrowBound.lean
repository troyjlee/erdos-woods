import Three.BeneluxNarrowDivisors

/-! # Bounding the parameter when the integral quotient is small -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Fifth

private def loss (A : ℤ) : ℤ :=
  172032*A^4-786432*A^3+5308416*A^2-36700160*A+205520896

private theorem estimates {A u : ℤ} (ap : 129≤A) (lo : 12950≤u) (hi : u≤14500) :
    A^5 ≤ mainPart A+14336+u ∧ mainPart A+14336+u ≤ (A+9)*A^4 ∧
    165900*A^4 ≤ loss A ∧ (172032*A-786432)*A^3 ≤ loss A ∧ loss A ≤ 172032*A^4 := by
  let q := A-129
  have qp : 0≤q := by unfold q;omega
  have u0 : 0≤u := by omega
  unfold mainPart loss
  rw [show A=q+129 by unfold q;ring]
  refine ⟨sub_nonneg.mp ?_,?_,sub_nonneg.mp ?_,sub_nonneg.mp ?_,sub_nonneg.mp ?_⟩
  · ring_nf;positivity
  · apply le_trans (add_le_add_right hi _)
    apply sub_nonneg.mp
    ring_nf;positivity
  all_goals ring_nf;positivity

theorem narrow {A u k : ℤ} (ap : 129≤A) (res : A%8=1) (lo : 12950≤u) (hi : u≤14500)
    (ne : u≠14336) (eq : (mainPart A+2*u)^2=A^10+16*A^9-8*k)
    (small : 32768*|k|≤A^5) : test u A = true := by
  obtain ⟨l,r,f,b,c⟩ := estimates ap lo hi
  let d := 14336-u
  have e : 2*k=d*(mainPart A+14336+u)-loss A := by
    unfold d loss mainPart at *
    linarith only [eq]
  have pa : 0<A := by omega
  have p4 : 0<A^4 := by positivity
  have a : 0<d := by
    by_contra! bad
    have n : d≤ -1 := by unfold d at *;omega
    have t := mul_le_mul_of_nonneg_right n (le_trans (by positivity : 0≤A^5) l)
    linarith only [e,t,l,f,small,neg_le_abs k,p4,show 0<A^5 by positivity]
  have dl := mul_le_mul_of_nonneg_left l a.le
  have dr := mul_le_mul_of_nonneg_left r a.le
  have h : 16384*d*A≤16384*172032+A := by
    apply le_of_mul_le_mul_right _ p4
    linarith only [e,dl,c,small,le_abs_self k]
  have ah : A≤172044 := by nlinarith only [h,show 1≤d by omega,pa]
  have last : A*d≤172044 := by linarith only [h,ah]
  have j : 165888≤d*(A+9) := by
    apply le_of_mul_le_mul_right _ p4
    linarith only [e,dr,f,small,neg_le_abs k,mul_le_mul_of_nonneg_right ah p4.le,p4]
  have k0 : 786432≤6*d*A := by
    linarith only [j,mul_le_mul_of_nonneg_left ap a.le,a]
  have first : 172020≤(A+15)*d := by
    apply le_of_mul_le_mul_right _ p4
    linarith only [e,dr,b,small,neg_le_abs k,mul_le_mul_of_nonneg_right ah p4.le,p4,
      mul_le_mul_of_nonneg_right k0 (show 0≤A^3 by positivity)]
  have z : 0≤A := pa.le
  have v : 0≤d := a.le
  have t := narrowTest (d:=d.toNat) (A:=A.toNat) (by omega) (by unfold d;omega)
    (by omega) (by omega) (by
      zify;rw [Int.toNat_of_nonneg z,Int.toNat_of_nonneg v];exact first)
    (by zify;rw [Int.toNat_of_nonneg z,Int.toNat_of_nonneg v];exact last)
  rw [Int.toNat_of_nonneg z,show ((14336-d.toNat:ℕ):ℤ)=u by unfold d;omega] at t
  exact t

#print axioms narrow
end ErdosWoods.Three.Benelux.Dividing.Nine.Fifth
