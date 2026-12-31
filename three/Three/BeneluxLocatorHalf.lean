import Three.BeneluxLocatorPowers
import Three.BeneluxLocatorTwo

/-! # Arithmetic exclusion under the center cap Y² ∣ X¹⁹ -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator
variable {X V B N h δ s : ℕ}

private theorem reduced (large : 1000<X) (high : 512≤h) (choice : δ=1 ∨ δ=2)
    (hn : N+δ=h) (cp : h.Coprime δ) (hs : h≤s) (even : δ=1 → s=2*h)
    (form : δ*V+N=h*X^2) (prod : V*B=X^9) (fresh : ¬V∣X^8) (cap : V^2∣X^17)
    (init : X<2^43 ∧ s^3<2^62*X) (shorten : X<2^32 → s^3<2^56*X)
    (improve : X^96≤2^160*s^89 → X<2^26 ∧ s^3<2^53*X) : False := by
  have xp : 0<X := by omega
  have vp := Nat.pos_of_mul_pos_right (prod.symm ▸ (by positivity : 0<X^9))
  have np : 0<N := by omega
  obtain ⟨dp,_,_,R,e,co,dv,c,l⟩ := normalized high (by omega) hn cp form xp prod fresh
  obtain ⟨dn,big,bd,dx⟩ := powers vp np hn form cp cap e co (by omega)
  by_cases t : X / X.gcd B=2
  · rw [t] at e co c l dn big dx
    have one : δ=1 := by
      by_contra bad
      rw [show δ=2 by omega] at cp
      have a := Nat.coprime_two_right.mp cp
      have b := (show 2∣(2:ℕ)^4 by decide).trans dn
      rw [Nat.odd_iff] at a
      omega
    subst δ
    simp only [one_mul,one_pow] at form c l
    have lim := (Nat.pow_le_pow_left hs 3).trans_lt init.2
    obtain ⟨sx,_⟩ := quartic_low hn form co dv c l e lim
    have use := shorten (by omega)
    rw [even rfl,mul_pow,show 56=3+53 by decide,pow_add,mul_assoc] at use
    have lo : h^3<2^53*X := Nat.lt_of_mul_lt_mul_left use
    exact two large (by decide : 2≤2) dx big (Dvd.intro_left R e) hn form np fresh
      co dv c l e (lo.trans_le (Nat.mul_le_mul_right X (by decide)))
  have u : s^3<2^105 := init.2.trans_le
    ((Nat.mul_le_mul_left _ init.1.le).trans (by decide +kernel))
  exact greater large choice hn hs form co cp dv c l e (by omega) dn bd u improve dx big np fresh

theorem half (large : 1000<X) (lo : 1155≤s) (form : 2*V+(s-2)=s*X^2)
    (prod : V*B=X^9) (fresh : ¬V∣X^8) (cap : V^2∣X^17)
    (init : X<2^43 ∧ s^3<2^62*X) (shorten : X<2^32 → s^3<2^56*X)
    (improve : X^96≤2^160*s^89 → X<2^26 ∧ s^3<2^53*X) : False := by
  by_cases even : 2∣s
  · let h := s/2
    have eq : s=2*h := by unfold h;omega
    have f : 1*V+(h-1)=h*X^2 := by rw [eq,mul_assoc] at form;omega
    exact reduced large (by omega : 512≤h) (Or.inl rfl) (by omega) (by simp)
      (by omega) (fun _ => eq) f prod fresh cap init shorten improve
  exact reduced large (by omega : 512≤s) (Or.inr rfl) (by omega)
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))) le_rfl (by omega)
    form prod fresh cap init shorten improve

#print axioms half
end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator
