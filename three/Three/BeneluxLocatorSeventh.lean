import Three.BeneluxLocatorDescent
import Three.BeneluxLocatorSeven
import Three.BeneluxLocatorThree

/-!
# From a center ratio above 19/2 to one above 67/7

If 17e < 2f and 7f ≤ 60e then e ≥ 7, f ≥ 60 and f ≥ 8e+4.
Applied to the valuations of X,V this leaves only the primes 2 and 3.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator

variable {X V B N h s δ : ℕ}

private theorem witness (xp : 0<X) (vp : 0<V) (prod : V*B=X^9)
    (fresh : ¬V^2∣X^17) (cap : V^7∣X^60) (size : V<2^121) :
    (2^7∣X ∧ 2^60∣V ∧ 16≤X/X.gcd B) ∨ (3^7∣X ∧ 3^60∣V) := by
  rw [←Nat.factorization_le_iff_dvd (by positivity) (by positivity),
    Nat.factorization_pow,Nat.factorization_pow] at fresh
  have bad : ∃ p : ℕ, 17*X.factorization p<2*V.factorization p := by
    by_contra! all
    apply fresh;intro p
    simpa only [Finsupp.smul_apply,smul_eq_mul] using all p
  obtain ⟨p,more⟩ := bad
  have mem : p∈V.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]
    omega
  have pr := Nat.prime_of_mem_primeFactors mem
  have upper := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr cap p
  rw [Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,
    Finsupp.smul_apply,smul_eq_mul,smul_eq_mul] at upper
  have px : p^7∣X := (pr.pow_dvd_iff_le_factorization xp.ne').mpr (by omega)
  have pv : p^60∣V := (pr.pow_dvd_iff_le_factorization vp.ne').mpr (by omega)
  have small : p<5 := by
    by_contra! ge
    exact ((Nat.le_of_dvd vp pv).trans_lt size).not_ge
      ((by decide +kernel : (2:ℕ)^121≤5^60).trans (Nat.pow_le_pow_left ge _))
  have cases : p=2 ∨ p=3 := by
    have := pr.two_le
    have ne : p≠4 := by rintro rfl;exact (by decide : ¬Nat.Prime 4) pr
    omega
  rcases cases with rfl|rfl
  · refine Or.inl ⟨px,pv,?_⟩
    let D := X/X.gcd B
    have gp := Nat.gcd_pos_of_pos_left B xp
    have x : D*X.gcd B=X := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have dp : 0<D := Nat.pos_of_mul_pos_right (x.symm ▸ xp)
    have vd : V∣D*X^8 := by
      refine Dvd.intro (B/X.gcd B) ?_
      apply Nat.eq_of_mul_eq_mul_right gp
      rw [mul_assoc,Nat.div_mul_cancel (Nat.gcd_dvd_right _ _),prod,
        mul_right_comm D,x,←pow_succ']
    have le := (Nat.factorization_le_iff_dvd vp.ne' (by positivity)).mpr vd 2
    rw [Nat.factorization_mul dp.ne' (by positivity),Nat.factorization_pow,
      Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at le
    have q : 2^4∣D := (pr.pow_dvd_iff_le_factorization dp.ne').mpr (by omega)
    exact Nat.le_of_dvd dp q
  exact Or.inr ⟨px,pv⟩

private theorem split_prime (large : 1000<X) (high : 512≤h) (choice : δ=1 ∨ δ=2)
    (hn : N+δ=h) (cp : h.Coprime δ) (hs : h≤s) (even : δ=1 → 2*h=s)
    (form : δ*V+N=h*X^2) (prod : V*B=X^9) (fresh : ¬V∣X^8)
    (jump : ¬V^2∣X^17) (cap : V^7∣X^60)
    (init : X<2^43 ∧ s^3<2^62*X)
    (improve : 2*h=s → X^48≤2^56*h^49 → X<2^28 ∧ s^3<2^54*X) : False := by
  have xp : 0<X := by omega
  have vp := Nat.pos_of_mul_pos_right (prod.symm ▸ (by positivity : 0<X^9))
  have np : 0<N := by omega
  obtain ⟨dp,_,_,R,e,co,rd,c,l⟩ := normalized high (by omega) hn cp form xp prod fresh
  obtain ⟨sq,nf,big⟩ := power_gap form np cap e co rd (by omega) dp
  have sh : h<2^35 := by
    by_contra! ge
    exact init.2.not_ge ((Nat.mul_le_mul_left (2^62) init.1.le).trans
      ((by decide +kernel : (2:ℕ)^62*2^43≤(2^35)^3).trans
        (Nat.pow_le_pow_left (ge.trans hs) _)))
  have size : V<2^121 := by
    have dv := Nat.le_mul_of_pos_left V (show 0<δ by omega)
    exact (show V<h*X^2 by omega).trans_le
      ((Nat.mul_le_mul sh.le (Nat.pow_le_pow_left init.1.le 2)).trans (by decide +kernel))
  rcases witness xp vp prod jump cap size with ⟨dx,dv,d⟩|⟨dx,dv⟩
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
    obtain ⟨sx,lim⟩ := improve (even rfl) (eighth_descent large d big hn form co rd c l e)
    have sm : h<2^30 := by
      by_contra! ge
      exact lim.not_ge ((Nat.mul_le_mul_left (2^54) sx.le).trans
        ((by decide +kernel : (2:ℕ)^54*2^28≤(2^30)^3).trans
          (Nat.pow_le_pow_left (ge.trans hs) _)))
    exact seven form hn dv dx sq nf (by omega) sm vp np
  exact three choice cp form hn dv dx sq nf init.1 sh vp np

theorem seventh (large : 1000<X) (lo : 1155≤s) (form : 2*V+(s-2)=s*X^2)
    (prod : V*B=X^9) (fresh : ¬V∣X^8) (jump : ¬V^2∣X^17) (cap : V^7∣X^60)
    (init : X<2^43 ∧ s^3<2^62*X)
    (improve : ∀ h : ℕ, 2*h=s → X^48≤2^56*h^49 → X<2^28 ∧ s^3<2^54*X) :
    False := by
  by_cases even : 2∣s
  · let h := s/2
    have eq : s=2*h := by unfold h;omega
    have f : 1*V+(h-1)=h*X^2 := by rw [eq,mul_assoc] at form;omega
    exact split_prime large (by omega : 512≤h) (Or.inl rfl) (by omega) (by simp)
      (by omega) (fun _ => eq.symm) f prod fresh jump cap init (improve h)
  exact split_prime large (by omega : 512≤s) (Or.inr rfl) (by omega)
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))) le_rfl (by omega)
    form prod fresh jump cap init (improve s)

#print axioms seventh
end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator
