import Three.BeneluxTenHeight
import Three.BeneluxTenScan

/-! # No match has all center valuation ratios strictly below ten -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator.Ten
variable {X V B N h δ s p : ℕ}

private theorem reduced (large : 1000<X) (high : 512≤h) (choice : δ=1 ∨ δ=2)
    (hn : N+δ=h) (cp : h.Coprime δ) (hs : h≤s) (even : δ=1 → 2*h=s)
    (form : δ*V+N=h*X^2) (prod : V*B=X^9) (fresh : ¬V∣X^8)
    (lim : Strict X V) (pr : p.Prime) (px : p∣X) (hi : 26*X.factorization p<3*V.factorization p)
    (init : X<2^44 ∧ s^3<2^64*X)
    (firstBound : X^48≤2^80*s^49 → X<2^32 ∧ s<2^30)
    (lastBound : X^16≤2^16*s^15 → X<2^26 ∧ s<2^26)
    (evenBound : 2*h=s → X^16≤2^16*h^15 → X<2^24 ∧ h<2^24) : False := by
  have xp : 0<X := by omega
  have vp := Nat.pos_of_mul_pos_right (prod.symm ▸ (by positivity : 0<X^9))
  have np : 0<N := by omega
  obtain ⟨dp,_,dn,R,e,co,rd,c,l⟩ := normalized high (by omega) hn cp form xp prod fresh
  obtain ⟨dx,dv,pd,pb,bd,zx,all⟩ := support xp vp prod lim pr px hi
  obtain ⟨sq,nf,zn,big⟩ := powers vp np form prod dp dn e co rd (by omega) bd zx
  have bound := heights large choice hn hs form co cp rd c l e (by omega)
    zn big bd all pr.two_le pd pb init firstBound
  obtain ⟨sx,ss⟩ := lastBound (bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)))
  have sm : h<2^27 := by omega
  let D := X/X.gcd B
  let b := D.gcd (X.gcd B)
  have bp : 0<b := Nat.pos_of_dvd_of_pos bd (by omega)
  have small : p<6 := by
    by_contra! ge
    have q : 6*6^3≤b*D := Nat.mul_le_mul (ge.trans (Nat.le_of_dvd bp pb))
      ((Nat.pow_le_pow_left ge 3).trans (Nat.le_of_dvd (by omega) pd))
    exact big.not_ge ((Nat.pow_le_pow_left (show N≤2^26 by omega) _).trans
      ((by decide +kernel : ((2:ℕ)^26)^3≤(6*6^3)^8).trans (Nat.pow_le_pow_left q _)))
  apply ten_scan large choice cp form hn dv dx sq nf sx sm np
  by_cases two : p=2
  · have d2 : 2∣D := (dvd_pow_self 2 (by decide : 3≠0)).trans (by rwa [two] at pd)
    have nd := (dvd_pow_self _ (by decide : 2≠0)).trans dn
    have nd2 := d2.trans nd
    have one : δ=1 := by
      by_contra bad
      rw [show δ=2 by omega] at cp
      have odd := Nat.odd_iff.mp (Nat.coprime_two_right.mp cp)
      omega
    exact Or.inl ⟨two,(evenBound (even one) bound).1⟩
  have pl := pr.two_le
  have ne : p≠4 := by rintro rfl;exact (by decide : ¬Nat.Prime 4) pr
  omega

theorem impossible (large : 1000<X) (lo : 1155≤s) (form : 2*V+(s-2)=s*X^2)
    (prod : V*B=X^9) (fresh : ¬V∣X^8)
    (lim : Strict X V) (pr : p.Prime) (px : p∣X) (hi : 26*X.factorization p<3*V.factorization p)
    (init : X<2^44 ∧ s^3<2^64*X)
    (firstBound : X^48≤2^80*s^49 → X<2^32 ∧ s<2^30)
    (lastBound : X^16≤2^16*s^15 → X<2^26 ∧ s<2^26)
    (evenBound : ∀ h : ℕ, 2*h=s → X^16≤2^16*h^15 → X<2^24 ∧ h<2^24) :
    False := by
  by_cases even : 2∣s
  · let h := s/2
    have eq : s=2*h := by unfold h;omega
    have f : 1*V+(h-1)=h*X^2 := by rw [eq,mul_assoc] at form;omega
    exact reduced large (by omega : 512≤h) (Or.inl rfl) (by omega) (by simp)
      (by omega) (fun _ => eq.symm) f prod fresh lim pr px hi init firstBound lastBound
      (evenBound h)
  exact reduced large (by omega : 512≤s) (Or.inr rfl) (by omega)
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))) le_rfl (by omega)
    form prod fresh lim pr px hi init firstBound lastBound (evenBound s)

#print axioms impossible
end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator.Ten
