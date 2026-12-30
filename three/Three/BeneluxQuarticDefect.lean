import Three.BeneluxQuarticBound

/-!
# Reduction of a putative ratio at most 127/14

The relative cap implies V¹⁴ ∣ X¹¹³. Thus V²⁸ divides N¹¹³.
Writing N⁴/V = R/D in lowest terms forces D²⁸ ∣ N and D¹¹³ ∣ V.
Since R exceeds N, the explicit bound on N³ leaves only D=2.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth

private theorem two {V N D R : ℕ} (vp : 0<V) (np : 0<N) (dp : 1<D)
    (vd : V^28∣N^113) (e : R*V=D*N^4) (co : D.Coprime R)
    (nr : N<R) (ub : N^3<2^163) : D=2 ∧ 2^28∣N ∧ 2^113≤V := by
  have dn : D^28∣N := by
    apply (co.pow 28 28).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_right (by positivity : 0<N^112)
    rw [show D^28*N^112=(D*N^4)^28 by ring,←e,mul_pow,
      mul_assoc (R^28),←pow_succ' N 112]
    exact Nat.mul_dvd_mul (dvd_refl _) vd
  have dv : D^113 ∣ V := by
    apply (co.pow_left 113).dvd_of_dvd_mul_left
    rw [e,show D^113=D*(D^28)^4 by ring]
    exact Nat.mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd dn _)
  have small : D^112 < N^3 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (N*D))
    calc
      _ = N*D^113 := by ring
      _ < R*V := Nat.mul_lt_mul_of_lt_of_le nr (Nat.le_of_dvd vp dv) (by positivity)
      _ = _ := by rw [e];ring
  have dd : D=2 := by
    by_contra bad
    exact (small.trans ub).not_ge ((by decide +kernel : (2:ℕ)^163≤3^112).trans
      (Nat.pow_le_pow_left (show 3≤D by omega) _))
  subst D
  exact ⟨rfl,dn,Nat.le_of_dvd vp dv⟩

theorem quartic_defect {X V B s : ℕ} (xp : 0<X) (lo : 1155≤s)
    (form : 2*V+(s-2)=s*X^2) (prod : V*B=X^9) (fresh : ¬V∣X^8)
    (cap : V^14∣X^113) (ub : s^3<2^163) (lim : s^3<2^98*X) : False := by
  let N := reducedGap s
  have vp := Nat.pos_of_mul_pos_right (prod.symm ▸ (by positivity : 0<X^9))
  have np : 0<N := by unfold N reducedGap;split <;> omega
  have ns : N≤s := by unfold N reducedGap;split <;> omega
  have dt : V.gcd (X^2) ∣ N := by
    unfold N reducedGap
    split
    · have e : V+(s/2-1)=s/2*X^2 := by
        rw [show s=2*(s/2) by omega,mul_assoc] at form
        omega
      apply (Nat.dvd_add_iff_right (Nat.gcd_dvd_left V (X^2))).mpr
      rw [e];exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_left V (X^2)) 2)).mpr
    rw [form];exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  have vd : V^28∣N^113 := by
    have f : V^28 ∣ (X^2)^113 := by
      rw [←pow_mul,mul_comm 2,pow_mul,show 28=14*2 by decide,pow_mul]
      exact pow_dvd_pow_of_dvd cap 2
    exact (Nat.dvd_gcd (pow_dvd_pow V (by decide : 28≤113)) f).trans
      (by rw [Nat.pow_gcd_pow];exact pow_dvd_pow_of_dvd dt 113)
  obtain ⟨dp,_,_,R,e,co,_,nr⟩ := normalized_gap xp (by omega) form prod fresh
  obtain ⟨dd,dn,big⟩ := two vp np dp vd e co nr ((Nat.pow_le_pow_left ns _).trans_lt ub)
  have high := Nat.le_of_dvd np dn
  have ev : 2∣s := by
    by_contra bad
    have even := (show 2∣(2:ℕ)^28 by decide).trans dn
    unfold N reducedGap at even
    rw [ite_eq_right bad] at even
    omega
  let h := s/2
  have eq : s=2*h := by unfold h;omega
  have hn : N+1=h := by unfold N reducedGap h;rw [ite_eq_left ev];omega
  have f : V+N=h*X^2 := by rw [eq,mul_assoc] at form;omega
  have bound : N≤X^2 := by
    by_contra! sm
    have low : s≤2^55 := by
      by_contra! bad
      exact ub.not_ge ((by decide : (2:ℕ)^163≤(2^55)^3).trans (Nat.pow_le_pow_left bad.le _))
    have z := Nat.mul_le_mul (show h≤2^55 by omega) (show X^2≤2^55 by omega)
    omega
  have z : h^3<2^95*X := by
    rw [eq,mul_pow] at lim
    rw [show 98=3+95 by decide,pow_add,mul_assoc] at lim
    exact Nat.lt_of_mul_lt_mul_left lim
  obtain ⟨_,_,_,R',e',co',dv,c,l⟩ := normalized (by omega : 512≤h)
    (by decide : 1≤2) hn (by simp) (by rw [one_mul];exact f) xp prod fresh
  rw [dd] at e' co' c l
  exact quartic_bound hn f bound co' dv c l e' high big z

#print axioms quartic_defect
end ErdosWoods.Three.Benelux.Dividing.Tenth
