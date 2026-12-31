import Three.BeneluxFifthPower
import Three.BeneluxLocatorFiveScan

/-! # Arithmetic reduction at Y⁵ ∣ X⁴⁸ to three prime power tests -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator.Fifth
variable {X V N h δ D R B s : ℕ}

private theorem primes {p : ℕ} (pr : p.Prime) (pd : p^3∣D) (dp : 0<D)
    (mass : D^40*R^3≤N^12) (nr : N<R) (np : 0<N) (nh : N<2^35) :
    p=2 ∨ p=3 ∨ p=5 := by
  have b : D^40≤N^9 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<N^3 by positivity)
    calc
      _ ≤ D^40*R^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left nr.le _)
      _ ≤ N^12 := mass
      _ = _ := by ring
  have u : p<7 := by
    by_contra! bad
    have ge := (Nat.pow_le_pow_left bad 3).trans (Nat.le_of_dvd dp pd)
    exact (b.trans_lt (Nat.pow_lt_pow_left nh (by decide))).not_ge
      ((by decide +kernel : ((2:ℕ)^35)^9≤(7^3)^40).trans (Nat.pow_le_pow_left ge _))
  have ne : p≠4 := by rintro rfl;exact (by decide : ¬Nat.Prime 4) pr
  have ns : p≠6 := by rintro rfl;exact (by decide : ¬Nat.Prime 6) pr
  have := pr.two_le
  omega

private theorem split_prime (large : 1000<X) (high : 512≤h) (choice : δ=1 ∨ δ=2)
    (hn : N+δ=h) (cp : h.Coprime δ) (hs : h≤s) (even : δ=1 → 2*h=s)
    (form : δ*V+N=h*X^2) (prod : V*B=X^9) (fresh : ¬V∣X^8)
    (jump : ¬V^7∣X^60) (cap : V^5∣X^43) (init : X<2^43 ∧ s^3<2^62*X)
    (general : X^48≤2^80*s^49 → X<2^31 ∧ s<2^29)
    (halve : 2*h=s → X^48≤2^56*h^49 → X<2^28 ∧ s^3<2^54*X)
    (last : 2*h=s → X^20≤2^10*h^17 → X<2^20 ∧ h<2^23) : False := by
  have xp : 0<X := by omega
  have vp := Nat.pos_of_mul_pos_right (prod.symm ▸ (by positivity : 0<X^9))
  have np : 0<N := by omega
  obtain ⟨dp,_,_,R,e,co,rd,c,l⟩ := normalized high (by omega) hn cp form xp prod fresh
  obtain ⟨sq,nf,dn,mass⟩ := power_gap form np cap e co rd dp
  have sh : h<2^35 := by
    by_contra! ge
    exact init.2.not_ge ((Nat.mul_le_mul_left (2^62) init.1.le).trans
      ((by decide +kernel : (2:ℕ)^62*2^43≤(2^35)^3).trans
        (Nat.pow_le_pow_left (ge.trans hs) _)))
  obtain ⟨p,pr,px,pv,pd⟩ := witness xp vp prod jump cap
  have est := heights large choice hn hs form co cp rd c l e
  rcases primes pr pd (by omega) mass (by omega) np (by omega) with rfl|rfl|rfl
  · have eight : 8∣X/X.gcd B := pd
    have dn2 := ((show 2∣(8:ℕ) by decide).trans eight).trans
      ((dvd_pow_self _ (by decide : 3≠0)).trans dn)
    have one : δ=1 := by
      by_contra bad
      rw [show δ=2 by omega] at cp
      have odd := Nat.odd_iff.mp (Nat.coprime_two_right.mp cp)
      omega
    obtain ⟨sx,sm⟩ := (est (Nat.le_of_dvd (by omega) eight) dn mass sh np (Or.inl eight)
      even general (fun t => halve (even t)) (fun t => last (even t))).2 eight one
    exact five_scan choice cp form hn pv px sq nf
      ((Nat.pow_le_pow_left sx.le 2).trans (by decide +kernel)) sh vp np
      (Or.inl ⟨rfl,one,sm⟩)
  · have cube : 27∣X/X.gcd B := pd
    have lg := Nat.le_of_dvd (by omega) cube
    obtain ⟨sx,sm⟩ := (est (by omega) dn mass sh np (Or.inr cube) even general
      (fun t => halve (even t)) (fun t => last (even t))).1
    exact five_scan choice cp form hn pv px sq nf
      ((Nat.pow_le_pow_left sx.le 2).trans (by decide +kernel)) sh vp np
      (Or.inr (Or.inl ⟨rfl,sm⟩))
  exact five_scan choice cp form hn pv px sq nf
    ((Nat.pow_le_pow_left init.1.le 2).trans (by decide +kernel)) sh vp np
    (Or.inr (Or.inr rfl))

theorem fifth (large : 1000<X) (lo : 1155≤s) (form : 2*V+(s-2)=s*X^2)
    (prod : V*B=X^9) (fresh : ¬V∣X^8) (jump : ¬V^7∣X^60) (cap : V^5∣X^43)
    (init : X<2^43 ∧ s^3<2^62*X)
    (general : X^48≤2^80*s^49 → X<2^31 ∧ s<2^29)
    (halve : ∀ h : ℕ, 2*h=s → X^48≤2^56*h^49 → X<2^28 ∧ s^3<2^54*X)
    (last : ∀ h : ℕ, 2*h=s → X^20≤2^10*h^17 → X<2^20 ∧ h<2^23) :
    False := by
  by_cases even : 2∣s
  · let h := s/2
    have eq : s=2*h := by unfold h;omega
    have f : 1*V+(h-1)=h*X^2 := by rw [eq,mul_assoc] at form;omega
    exact split_prime large (by omega : 512≤h) (Or.inl rfl) (by omega) (by simp)
      (by omega) (fun _ => eq.symm) f prod fresh jump cap init general (halve h) (last h)
  exact split_prime large (by omega : 512≤s) (Or.inr rfl) (by omega)
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))) le_rfl (by omega)
    form prod fresh jump cap init general (halve s) (last s)

#print axioms fifth
end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator.Fifth
