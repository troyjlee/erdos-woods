import Three.BeneluxThirdPower
import Three.BeneluxBoundaryHeight
import Three.BeneluxBoundaryScan

/-! # Exclusion of both equality pairs at 29/3 -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator.Boundary

variable {X V B N h δ s p : ℕ}

private theorem powers (pr : p.Prime) (xp : 0<X) (vp : 0<V) (prod : V*B=X^9)
    (pair : (X.factorization p=3 ∧ V.factorization p=26) ∨
      (X.factorization p=6 ∧ V.factorization p=52)) :
    p^3∣X ∧ p^26∣V ∧ p^2∣X/X.gcd B := by
  have px : p^3∣X := (pr.pow_dvd_iff_le_factorization xp.ne').mpr (by omega)
  have pv : p^26∣V := (pr.pow_dvd_iff_le_factorization vp.ne').mpr (by omega)
  refine ⟨px,pv,?_⟩
  let D := X/X.gcd B
  have gp := Nat.gcd_pos_of_pos_left B xp
  have x : D*X.gcd B=X := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have dp : 0<D := Nat.pos_of_mul_pos_right (x.symm ▸ xp)
  have vd : V∣D*X^8 := by
    refine Dvd.intro (B/X.gcd B) ?_
    apply Nat.eq_of_mul_eq_mul_right gp
    rw [mul_assoc,Nat.div_mul_cancel (Nat.gcd_dvd_right _ _),prod,
      mul_right_comm D,x,←pow_succ']
  have le := (Nat.factorization_le_iff_dvd vp.ne' (by positivity)).mpr vd p
  rw [Nat.factorization_mul dp.ne' (by positivity),Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at le
  exact (pr.pow_dvd_iff_le_factorization dp.ne').mpr (by omega)

private theorem reduced (large : 1000<X) (high : 512≤h) (choice : δ=1 ∨ δ=2)
    (hn : N+δ=h) (cp : h.Coprime δ) (hs : h≤s)
    (form : δ*V+N=h*X^2) (prod : V*B=X^9) (fresh : ¬V∣X^8)
    (pr : p.Prime) (cap : V^3∣X^26)
    (pair : (X.factorization p=3 ∧ V.factorization p=26) ∨
      (X.factorization p=6 ∧ V.factorization p=52))
    (init : X<2^43 ∧ s^3<2^63*X)
    (firstBound : X^48≤2^80*s^49 → X<2^32 ∧ s<2^29)
    (lastBound : X^8≤2^8*s^7 → X<2^22 ∧ s<2^24) : False := by
  have xp : 0<X := by omega
  have vp := Nat.pos_of_mul_pos_right (prod.symm ▸ (by positivity : 0<X^9))
  have np : 0<N := by omega
  obtain ⟨dp,_,_,R,e,co,rd,c,l⟩ := normalized high (by omega) hn cp form xp prod fresh
  obtain ⟨sq,nf,dn,big⟩ := Third.power_gap form np cap e co rd (by omega) dp
  have sh : h<2^36 := by
    by_contra! ge
    exact init.2.not_ge ((Nat.mul_le_mul_left (2^63) init.1.le).trans
      ((by decide +kernel : (2:ℕ)^63*2^43≤(2^36)^3).trans
        (Nat.pow_le_pow_left (ge.trans hs) _)))
  obtain ⟨dx,dv,pd⟩ := powers pr xp vp prod pair
  obtain ⟨sx,sm⟩ := heights large choice hn hs form co cp rd c l e
    (by omega) dn big sh pr.two_le pd firstBound lastBound
  have small : p<8 := by
    by_contra! ge
    have pp := (Nat.pow_le_pow_left ge 2).trans (Nat.le_of_dvd (by omega) pd)
    exact (big.trans_le (show N≤h by omega) |>.trans sm).not_ge (Nat.pow_le_pow_left pp 4)
  have cases : p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by
    have := pr.two_le
    have n4 : p≠4 := by rintro rfl;exact (by decide : ¬Nat.Prime 4) pr
    have n6 : p≠6 := by rintro rfl;exact (by decide : ¬Nat.Prime 6) pr
    omega
  exact boundary_scan large choice form hn dv dx sq nf sx sm np cases

theorem impossible (large : 1000<X) (lo : 1155≤s) (form : 2*V+(s-2)=s*X^2)
    (prod : V*B=X^9) (fresh : ¬V∣X^8) (pr : p.Prime) (cap : V^3∣X^26)
    (pair : (X.factorization p=3 ∧ V.factorization p=26) ∨
      (X.factorization p=6 ∧ V.factorization p=52))
    (init : X<2^43 ∧ s^3<2^63*X)
    (firstBound : X^48≤2^80*s^49 → X<2^32 ∧ s<2^29)
    (lastBound : X^8≤2^8*s^7 → X<2^22 ∧ s<2^24) : False := by
  by_cases even : 2∣s
  · let h := s/2
    have eq : s=2*h := by unfold h;omega
    have f : 1*V+(h-1)=h*X^2 := by rw [eq,mul_assoc] at form;omega
    exact reduced large (by omega : 512≤h) (Or.inl rfl) (by omega) (by simp)
      (by omega) f prod fresh pr cap pair init firstBound lastBound
  exact reduced large (by omega : 512≤s) (Or.inr rfl) (by omega)
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))) le_rfl
    form prod fresh pr cap pair init firstBound lastBound

#print axioms impossible
end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator.Boundary
