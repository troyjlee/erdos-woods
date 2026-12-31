import Three.BeneluxThirdPower
import Three.BeneluxStrictHeight
import Three.BeneluxLocatorSeven
import Three.BeneluxLocatorThree

/-! # The cap of 29/3 requires one of its first two equality pairs -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator.Third

variable {X V B N h δ s p : ℕ}

private theorem split_prime (large : 1000<X) (high : 512≤h) (choice : δ=1 ∨ δ=2)
    (hn : N+δ=h) (cp : h.Coprime δ) (hs : h≤s) (even : δ=1 → 2*h=s)
    (form : δ*V+N=h*X^2) (prod : V*B=X^9) (fresh : ¬V∣X^8)
    (pr : p.Prime) (cap : V^3∣X^26) (hi : 43*X.factorization p<5*V.factorization p)
    (ne₃ : X.factorization p=3 → V.factorization p≠26)
    (ne₆ : X.factorization p=6 → V.factorization p≠52)
    (init : X<2^43 ∧ s^3<2^62*X)
    (improve : 2*h=s → X^48≤2^56*h^49 → X<2^28 ∧ s^3<2^54*X) : False := by
  have xp : 0<X := by omega
  have vp := Nat.pos_of_mul_pos_right (prod.symm ▸ (by positivity : 0<X^9))
  have np : 0<N := by omega
  obtain ⟨dp,_,_,R,e,co,rd,c,l⟩ := normalized high (by omega) hn cp form xp prod fresh
  obtain ⟨sq,nf,dn3,big⟩ := power_gap form np cap e co rd (by omega) dp
  have sh : h<2^35 := by
    by_contra! ge
    exact init.2.not_ge ((Nat.mul_le_mul_left (2^62) init.1.le).trans
      ((by decide +kernel : (2:ℕ)^62*2^43≤(2^35)^3).trans
        (Nat.pow_le_pow_left (ge.trans hs) _)))
  have size : V<2^121 := by
    have dv := Nat.le_mul_of_pos_left V (show 0<δ by omega)
    exact (show V<h*X^2 by omega).trans_le
      ((Nat.mul_le_mul sh.le (Nat.pow_le_pow_left init.1.le 2)).trans (by decide +kernel))
  obtain ⟨dx,dv,pd⟩ := witness pr xp vp prod cap hi ne₃ ne₆
  have small : p<5 := by
    by_contra! ge
    exact ((Nat.le_of_dvd vp dv).trans_lt size).not_ge
      ((by decide +kernel : (2:ℕ)^121≤5^60).trans (Nat.pow_le_pow_left ge _))
  have cases : p=2 ∨ p=3 := by
    have := pr.two_le
    have ne : p≠4 := by rintro rfl;exact (by decide : ¬Nat.Prime 4) pr
    omega
  rcases cases with rfl|rfl
  · have dn : 2∣N := by
      apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right
        ((show 2∣(2:ℕ)^60 by decide).trans dv) δ)).mpr
      rw [form]
      exact dvd_mul_of_dvd_right (dvd_pow ((show 2∣(2:ℕ)^7 by decide).trans dx)
        (by decide)) _
    have one : δ=1 := by
      by_contra bad
      rw [show δ=2 by omega] at cp
      have odd := Nat.odd_iff.mp (Nat.coprime_two_right.mp cp)
      omega
    subst δ
    simp only [one_pow,one_mul] at form c l
    have d : 32≤X/X.gcd B := Nat.le_of_dvd (by omega) pd
    obtain ⟨sx,lim⟩ := improve (even rfl) (strict_descent large d big dn3 hn form co rd c l e)
    have sm : h<2^30 := by
      by_contra! ge
      exact lim.not_ge ((Nat.mul_le_mul_left (2^54) sx.le).trans
        ((by decide +kernel : (2:ℕ)^54*2^28≤(2^30)^3).trans
          (Nat.pow_le_pow_left (ge.trans hs) _)))
    exact seven form hn dv dx sq nf (by omega) sm vp np
  exact three choice cp form hn dv dx sq nf init.1 sh vp np

theorem third (large : 1000<X) (lo : 1155≤s) (form : 2*V+(s-2)=s*X^2)
    (prod : V*B=X^9) (fresh : ¬V∣X^8) (pr : p.Prime) (cap : V^3∣X^26) (hi : 43*X.factorization p<5*V.factorization p)
    (ne₃ : X.factorization p=3 → V.factorization p≠26)
    (ne₆ : X.factorization p=6 → V.factorization p≠52)
    (init : X<2^43 ∧ s^3<2^62*X)
    (improve : ∀ h : ℕ, 2*h=s → X^48≤2^56*h^49 → X<2^28 ∧ s^3<2^54*X) :
    False := by
  by_cases even : 2∣s
  · let h := s/2
    have eq : s=2*h := by unfold h;omega
    have f : 1*V+(h-1)=h*X^2 := by rw [eq,mul_assoc] at form;omega
    exact split_prime large (by omega : 512≤h) (Or.inl rfl) (by omega) (by simp)
      (by omega) (fun _ => eq.symm) f prod fresh pr cap hi ne₃ ne₆ init (improve h)
  exact split_prime large (by omega : 512≤s) (Or.inr rfl) (by omega)
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))) le_rfl (by omega)
    form prod fresh pr cap hi ne₃ ne₆ init (improve s)

#print axioms third
end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator.Third
