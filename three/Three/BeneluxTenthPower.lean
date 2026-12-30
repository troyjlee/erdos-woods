import Three.BeneluxTenthNormalized
import Three.BeneluxTenthHeight

/-!
# The jump above nine cannot use a dominant prime power

In the normalized multiplier N the exact power at a jumping prime
is p^(2e), where e is its valuation in X. The coprime numerator
forces the complementary part of N to have cube greater than p^(2e).
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Tenth

private theorem exact_order {X V N h δ p : ℕ} (xp : 0<X) (vp : 0<V)
    (np : 0<N) (form : δ*V+N=h*X^2) (cop : h.Coprime N)
    (pr : p.Prime) (pn : p∣N)
    (jump : 8*X.factorization p < V.factorization p) :
    N.factorization p=2*X.factorization p := by
  have d : p^(2*X.factorization p+1) ∣ V :=
    (pr.pow_dvd_iff_le_factorization vp.ne').mpr (by omega)
  have low : 2*X.factorization p ≤ N.factorization p := by
    apply (pr.pow_dvd_iff_le_factorization np.ne').mp
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right
      ((pow_dvd_pow p (Nat.le_succ _)).trans d) δ)).mpr
    rw [form,mul_comm 2,pow_mul]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Nat.ordProj_dvd X p) 2) _
  by_contra! bad
  have a := (pr.pow_dvd_iff_le_factorization np.ne').mpr
    (show 2*X.factorization p+1 ≤ N.factorization p by omega)
  have b := dvd_add (dvd_mul_of_dvd_right d δ) a
  rw [form] at b
  have c := ((cop.symm.of_dvd_left pn).pow_left _).dvd_of_dvd_mul_left b
  have f := (pr.pow_dvd_iff_le_factorization (pow_ne_zero 2 xp.ne')).mp c
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at f
  omega

theorem jump_restriction {X V B s p : ℕ} (high : 1000≤X) (lo : 1024≤s)
    (v : 2*V=2+s*(X^2-1)) (prod : V*B=X^9) (pr : p.Prime)
    (jump : 8*X.factorization p < V.factorization p) :
    let N := reducedGap s
    p ∣ X ∧ N.factorization p = 2*X.factorization p ∧
    p^(4*N.factorization p) < N^3 := by
  let N := reducedGap s
  let D := X / X.gcd B
  have xp : 0<X := by omega
  have vp : 0<V := by omega
  have np : 0<N := by unfold N reducedGap;split <;> omega
  have need (q : ℕ) (qp : 0<q) (h : V∣q*X^8) : p∣q := by
    have a := (Nat.factorization_le_iff_dvd vp.ne'
      (Nat.mul_pos qp (Nat.pow_pos xp)).ne').mpr h p
    rw [Nat.factorization_mul qp.ne' (pow_ne_zero 8 xp.ne'), Finsupp.add_apply,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at a
    by_contra bad
    rw [Nat.factorization_eq_zero_of_not_dvd bad] at a;omega
  have fresh : ¬V∣X^8 := fun h => pr.not_dvd_one (need 1 (by decide) (by simpa using h))
  have form : 2*V+(s-2)=s*X^2 := by
    linarith only [v,Nat.sub_add_cancel (show 2≤s by omega),congrArg (fun u : ℕ => s*u)
      (Nat.sub_add_cancel (show 1≤X^2 by nlinarith))]
  obtain ⟨dp,dx,dn,R,_,co,rd,lt⟩ := normalized_gap xp lo form prod fresh
  have pd := need D (by omega) (defect high lo v prod fresh).2.2.2.1
  have px := pd.trans dx
  have pn := (dvd_pow pd (by decide : 2≠0)).trans dn
  have ord : N.factorization p=2*X.factorization p := by
    by_cases ev : 2∣s
    · have f : 1*V+N=(s/2)*X^2 := by
        unfold N reducedGap
        rw [ite_eq_left ev]
        rw [show s=2*(s/2) by omega] at form
        rw [mul_assoc] at form
        omega
      have cp : (s/2).Coprime N := by
        have a : s/2=N+1 := by unfold N reducedGap; rw [ite_eq_left ev];omega
        rw [a];simp
      exact exact_order xp vp np f cp pr pn jump
    · have cp : s.Coprime N := by
        have a : s=2+N := by unfold N reducedGap;rw [ite_eq_right ev];omega
        rw [a,Nat.coprime_add_self_left]
        exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))).symm
      exact exact_order xp vp np (by unfold N reducedGap;rw [ite_eq_right ev];exact form :
        2*V+N=s*X^2) cp pr pn jump
  refine ⟨px,ord,?_⟩
  have pw : p^(4*N.factorization p) ∣ N^4 := by
    rw [mul_comm,pow_mul]
    exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd _ _) 4
  have bound := Nat.le_of_dvd (Nat.pow_pos np (n:=4))
    (((co.of_dvd_left pd).pow_left _).mul_dvd_of_dvd_of_dvd pw rd)
  change p^(4*N.factorization p) < N^3
  apply lt_of_mul_lt_mul_right _ np.le
  rw [←pow_succ]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left lt (Nat.pow_pos pr.pos)) bound

open Shared

theorem middle_filter {x y s : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (cap : y+1∣(x+1)^10) (fresh : ¬y+1∣(x+1)^9) :
    let N := reducedGap s
    ∃ p : ℕ, p.Prime ∧ p ∣ x+1 ∧
      9*(x+1).factorization p < (y+1).factorization p ∧
      N.factorization p = 2*(x+1).factorization p ∧
      p^(4*N.factorization p) < N^3 := by
  have big := dividing_start hx lt same l m r
  obtain ⟨s',low,e⟩ := dividing_gap_1155 (by omega) lt same l m r
  have lo : 1024≤s := by
    have : s=s' := Nat.eq_of_mul_eq_mul_left (by positivity) (gap.symm.trans e)
    omega
  obtain ⟨p,pr,px,j⟩ := high_factor (by omega) (by omega) (same 1 (by decide)) fresh
  obtain ⟨B,h⟩ := cap
  obtain ⟨V,f⟩ := m
  have vp := Nat.pos_of_mul_pos_left (f ▸ (by omega : 0<y+1))
  have v : 2*V=2+s*((x+1)^2-1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<x+1 by omega)
    rw [show (x+1)^2-1=x*(x+2) by exact Nat.sub_eq_of_eq_add (by ring)]
    linarith only [f,gap,Nat.sub_add_cancel lt.le]
  have prod : V*B=(x+1)^9 := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<x+1)
    rw [←mul_assoc,←f,←h,←pow_succ']
  refine ⟨p,pr,px,j,?_⟩
  rw [f,Nat.factorization_mul (by omega) vp.ne',Finsupp.add_apply] at j
  exact (jump_restriction (by omega) lo v prod pr (by omega)).2

#print axioms middle_filter
end ErdosWoods.Three.Benelux.Dividing.Tenth
