import Three.BeneluxHighPart
import Three.BeneluxTenthNormalized

/-!
# Splitting the center quotient at the eighth and ninth powers

Write G = gcd(V,X⁸), C = gcd(V,X⁹)/G, E = V/gcd(V,X⁹).
Then V = ECG. Each full prime power of X with tenfold growth
divides C. We have C⁸ ∣ G and G ∣ N⁴ for the reduced gap N.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.High
variable {X Y V E h δ N G C : ℕ}

theorem split_center (xp : 0<X) (vp : 0<V) (v : Y=X*V)
    (e : E=V / V.gcd (X^9)) :
    ∃ G C : ℕ, 0<G ∧ 0<C ∧ V=E*C*G ∧ G∣X^8 ∧ C∣X ∧
      C^8∣G ∧ highPart X Y ∣ C ∧ (¬V∣X^8 → 1<E*C) := by
  let G := V.gcd (X^8)
  let J := V.gcd (X^9)
  let C := J / G
  have gp : 0<G := Nat.gcd_pos_of_pos_left _ vp
  have jp : 0<J := Nat.gcd_pos_of_pos_left _ vp
  have gj : G∣J := Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    ((Nat.gcd_dvd_right _ _).trans (pow_dvd_pow _ (by decide : 8≤9)))
  have cp : 0<C := Nat.div_pos (Nat.le_of_dvd jp gj) gp
  have j : C*G=J := Nat.div_mul_cancel gj
  have eq : V=E*C*G := by rw [mul_assoc,j,e];exact (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
  have cs (p : ℕ) : C.factorization p =
      min (V.factorization p) (9*X.factorization p) -
      min (V.factorization p) (8*X.factorization p) := by
    unfold C
    rw [Nat.factorization_div gj,Finsupp.tsub_apply]
    unfold J G
    simp only [Nat.factorization_gcd vp.ne' (pow_ne_zero _ xp.ne'),Finsupp.inf_apply,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  refine ⟨G,C,gp,cp,eq,Nat.gcd_dvd_right _ _,?_,?_,?_,?_⟩
  · apply (Nat.factorization_le_iff_dvd cp.ne' xp.ne').mp
    intro p
    rw [cs]
    omega
  · apply (Nat.factorization_le_iff_dvd (pow_ne_zero 8 cp.ne') gp.ne').mp
    intro p
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,cs]
    unfold G
    rw [Nat.factorization_gcd vp.ne' (pow_ne_zero _ xp.ne'),Finsupp.inf_apply,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    omega
  · apply (Nat.factorization_le_iff_dvd (highPart_pos X Y).ne' cp.ne').mp
    intro p
    rw [cs,highPart_factorization,v,Nat.factorization_mul xp.ne' vp.ne',Finsupp.add_apply]
    split <;> omega
  · intro bad
    have ep : 0<E*C := Nat.pos_of_mul_pos_right (eq ▸ vp : 0<E*C*G)
    by_contra! le
    rw [show E*C=1 by omega,one_mul] at eq
    exact bad (eq ▸ Nat.gcd_dvd_right _ _)

theorem centered (hn : N+δ=h) (cop : h.Coprime δ)
    (form : δ*V+N=h*X^2) :
    V≡1 [MOD h] ∧ V.Coprime h ∧ N^4≡δ^4 [MOD h] := by
  have u : V ≡ 1 [MOD h] := by
    apply Nat.ModEq.cancel_left_of_coprime cop.gcd_eq_one
    apply Nat.ModEq.add_right_cancel' N
    rw [form,mul_one,add_comm δ,hn];simp [Nat.ModEq]
  have f : N^2 ≡ δ^2 [MOD h] := by
    rw [Nat.modEq_iff_dvd]
    refine ⟨(δ:ℤ)-N,?_⟩
    rw [←hn];push_cast;ring
  refine ⟨u,Nat.coprime_iff_gcd_eq_one.mpr (u.gcd_eq.trans (Nat.gcd_one_left h)),?_⟩
  simpa only [←pow_mul] using f.pow 2

theorem reduced (vp : 0<V) (np : 0<N) (eq : V=E*C*G)
    (gp : 0<G) (cp : 0<C) (gx : G∣X^8) (cx : C∣X) (cg : C^8∣G)
    (hn : N+δ=h) (cop : h.Coprime δ) (form : δ*V+N=h*X^2) (fresh : ¬V∣X^8) :
    ∃ n R : ℕ, 0<n ∧ 0<R ∧ N=C^2*n ∧ R*G=N^4 ∧ R≤n^4 ∧
      R≡δ^4*(E*C) [MOD h] ∧ R≠δ^4*(E*C) := by
  have gv : G∣V := eq ▸ dvd_mul_left _ _
  have cv := (pow_dvd_pow C (by decide : 2≤8)).trans (cg.trans gv)
  have cn : C^2∣N := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right cv δ)).mpr
    rw [form]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd cx 2) _
  obtain ⟨n,nn⟩ := cn
  have cut : N ≡ h*X^2 [MOD V] := by rw [←form];simp [Nat.ModEq]
  have fourth : N^4 ≡ h^4*X^8 [MOD V] := by
    simpa only [mul_pow,←pow_mul] using cut.pow 4
  obtain ⟨R,r⟩ := (fourth.dvd_iff gv).mpr (dvd_mul_of_dvd_right gx _)
  have rp : 0<R := Nat.pos_of_mul_pos_left (r ▸ (by positivity : 0<N^4))
  have npos : 0<n := Nat.pos_of_mul_pos_left (nn ▸ np : 0<C^2*n)
  have vr : V*R=N^4*(E*C) := by rw [eq,mul_assoc,←r,mul_comm]
  obtain ⟨u,vc,f⟩ := centered hn cop form
  refine ⟨n,R,npos,rp,nn,(mul_comm _ _).trans r.symm,?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (by positivity : 0<C^8)
    calc
      _ ≤ G*R := Nat.mul_le_mul_right _ (Nat.le_of_dvd gp cg)
      _ = (C^2*n)^4 := r.symm.trans (congrArg (·^4) nn)
      _ = _ := by ring
  · have t := (u.mul_right R).symm
    rw [one_mul,vr] at t
    exact t.trans (f.mul_right (E*C))
  · intro same
    rw [same,←mul_assoc] at vr
    have a : V*δ^4=N^4 := Nat.eq_of_mul_eq_mul_right
      (Nat.pos_of_mul_pos_right (eq ▸ vp : 0<E*C*G)) (by linarith only [vr])
    have b := (fourth.dvd_iff (dvd_refl V)).mp (Dvd.intro (δ^4) a)
    exact fresh ((vc.pow_right 4).dvd_of_dvd_mul_left b)

#print axioms reduced
end ErdosWoods.Three.Benelux.High
