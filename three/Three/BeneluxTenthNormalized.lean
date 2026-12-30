import Three.BeneluxTenthDefect

/-!
# The normalized defect and its coprime numerator

Let s=2h/δ in lowest terms, so δ is one or two. Put N=h−δ.
The denominator of N⁴/V in lowest terms is exactly D=X/gcd(X,B).
The complementary numerator is coprime to D and exceeds h.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Tenth

private theorem cancel_ratio {D E X V N h δ : ℕ}
    (vp : 0<V) (dp : 1<D) (ds : D^2∣N)
    (co : D.Coprime E) (id : V*E=D*X^8)
    (form : δ*V+N=h*X^2) (cop : h.Coprime δ)
    (hn : N+δ=h) (small : δ≤2) (high : 512≤h) :
    ∃ R : ℕ, R*V=D*N^4 ∧ D.Coprime R ∧ R∣N^4 ∧
      R ≡ δ^4*D [MOD h] ∧ h+δ^4*D ≤ R := by
  have cut : N ≡ h*X^2 [MOD V] := by rw [←form];simp [Nat.ModEq]
  have a := (cut.pow 4).mul_left' D
  rw [mul_pow,←pow_mul,mul_left_comm D (h^4),←id] at a
  have div : V ∣ D*N^4 := (a.dvd_iff (dvd_mul_left _ _)).mpr
    (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  obtain ⟨R,r⟩ := div
  have prop : D.Coprime R := by
    have q : R ≡ h^4*E [MOD D] := by
      apply Nat.ModEq.mul_left_cancel' vp.ne'
      rwa [r,mul_left_comm (h^4) V,mul_comm D V] at a
    have dh : D.Coprime h := by
      have c : N.Coprime h := by
        rw [←hn,add_comm,Nat.coprime_add_self_right]
        rwa [←hn,Nat.coprime_add_self_left] at cop
      exact c.of_dvd_left ((dvd_pow_self D (by decide : 2≠0)).trans ds)
    exact (Nat.coprime_iff_gcd_eq_one.mpr (q.gcd_eq.trans
      ((dh.pow_right 4).symm.mul_left co.symm).gcd_eq_one)).symm
  have u : V ≡ 1 [MOD h] := by
    apply Nat.ModEq.cancel_left_of_coprime cop.gcd_eq_one
    apply Nat.ModEq.add_right_cancel' N
    rw [form,mul_one,add_comm δ,hn];simp [Nat.ModEq]
  have f : N^2 ≡ δ^2 [MOD h] := by
    rw [Nat.modEq_iff_dvd]
    refine ⟨(δ:ℤ)-N,?_⟩
    rw [←hn];push_cast;ring
  have congr : R ≡ δ^4*D [MOD h] := by
    have q := (f.pow 2).mul_left D
    rw [←pow_mul,←pow_mul,r,mul_comm D] at q
    simpa only [one_mul] using (u.mul_right R).symm.trans q
  have bound : δ^4*D<h := by
    have a := Nat.le_of_dvd (show 0<N by omega) ds
    have b := Nat.mul_le_mul_right D (Nat.pow_le_pow_left small 4)
    have d : 16*D<h := by
      by_contra! low
      nlinarith only [a,hn,high,Nat.zero_le δ,Nat.pow_le_pow_left low 2]
    omega
  have ne : δ^4*D≠R := fun e => dp.ne' (prop.eq_one_of_dvd
    (by rw [←e];exact dvd_mul_left _ _))
  have lt : δ^4*D<R := by
    by_contra! low
    rw [Nat.ModEq,Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt (low.trans_lt bound)] at congr
    exact ne congr.symm
  have step := Nat.le_of_dvd (show 0<R-δ^4*D by omega)
    ((Nat.modEq_iff_dvd' lt.le).mp congr.symm)
  exact ⟨R,(mul_comm _ _).trans r.symm,prop,prop.symm.dvd_of_dvd_mul_left
    (by rw [r];exact dvd_mul_left _ _),congr,by omega⟩

theorem normalized {X V B N h δ : ℕ} (high : 512≤h) (small : δ≤2) (hn : N+δ=h)
    (cop : h.Coprime δ) (form : δ*V+N=h*X^2)
    (xp : 0<X) (prod : V*B=X^9) (fresh : ¬V∣X^8) :
    let D := X / X.gcd B
    1 < D ∧ D∣X ∧ D^2∣N ∧ ∃ R : ℕ, R*V=D*N^4 ∧ D.Coprime R ∧ R∣N^4 ∧
      R ≡ δ^4*D [MOD h] ∧ h+δ^4*D ≤ R := by
  let D := X / X.gcd B
  let E := B / X.gcd B
  let g := X.gcd B
  have vp := Nat.pos_of_mul_pos_right (prod.symm ▸ (by positivity : 0<X^9))
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ xp
  have x : D*g=X := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have b : E*g=B := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have co : D.Coprime E := Nat.coprime_div_gcd_div_gcd gp
  have dx : D∣X := Dvd.intro g x
  have id : V*E=D*X^8 := by
    apply Nat.eq_of_mul_eq_mul_right gp
    rw [mul_assoc,b,prod,mul_right_comm D,x,←pow_succ']
  have dp : 1<D := by
    have po := Nat.pos_of_dvd_of_pos dx xp
    by_contra! bad
    rw [show D=1 by omega,one_mul] at id
    exact fresh ⟨E,id.symm⟩
  have dv : D^2∣V := by
    apply (co.pow_left 2).dvd_of_dvd_mul_right
    rw [id]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd dx 2).trans (pow_dvd_pow X (by decide))) _
  have ds : D^2∣N := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right dv δ)).mpr
    rw [form]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd dx 2) _
  exact ⟨dp,dx,ds,cancel_ratio vp dp ds co id form cop hn small high⟩

/-- Odd s uses the odd part of the two-sided relation as is. For even
s the common factor two must first be cancelled. -/
def reducedGap (s : ℕ) : ℕ := if 2∣s then s/2-1 else s-2

theorem normalized_gap {X V B s : ℕ} (xp : 0<X) (lo : 1024≤s)
    (form : 2*V+(s-2)=s*X^2)
    (prod : V*B=X^9) (fresh : ¬V∣X^8) :
    let D := X / X.gcd B
    let N := reducedGap s
    1<D ∧ D∣X ∧ D^2∣N ∧ ∃ R : ℕ, R*V=D*N^4 ∧ D.Coprime R ∧ R∣N^4 ∧ N<R := by
  unfold reducedGap
  by_cases even : 2∣s
  · have f : 1*V+(s/2-1)=(s/2)*X^2 := by
      rw [show s=2*(s/2) by omega] at form
      rw [mul_assoc] at form
      omega
    obtain ⟨a,b,c,R,r,d,g,_,le⟩ := normalized (by omega : 512≤s/2) (by decide : 1≤2)
      (by omega : s/2-1+1=s/2) (by simp) f xp prod fresh
    simp only [ite_eq_left even]
    exact ⟨a,b,c,R,r,d,g,by omega⟩
  obtain ⟨a,b,c,R,r,d,g,_,le⟩ := normalized (by omega : 512≤s) (by decide : 2≤2)
    (by omega : s-2+2=s) (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega)))
    form xp prod fresh
  simp only [ite_eq_right even]
  exact ⟨a,b,c,R,r,d,g,by omega⟩

#print axioms normalized_gap
end ErdosWoods.Three.Benelux.Dividing.Tenth
