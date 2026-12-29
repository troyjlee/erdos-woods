import Three.BeneluxReverseEstimate
import Three.BeneluxReverseDrops
import Three.BeneluxReverseRoots

/-!
# Endpoint exclusion given the exact neighboring quotient

The known two-prime factor of M rules out M = 8. The two adjacent
positions then compress the entire problem to the bounded root test.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reverse.Edge

private theorem ground {X Y A N M p q : ℕ} {s : ℤ} (hx : 999 ≤ X)
    (hs : s=1 ∨ s = -1) (cube : X^3 = Y*A) (hn : (N:ℤ) = (X+s)*(X+2*s))
    (hm : (M:ℤ)*N = 4*((A:ℤ)+3*s*X+2)^2)
    (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (div : p*q ∣ M)
    (low : 6 ≤ p*q) : 8 < M := by
  have small : A ∣ (A.gcd X)^3 := by
    rw [←Nat.pow_gcd_pow]
    apply Nat.dvd_gcd (dvd_pow_self _ (by decide))
    rw [cube]
    exact dvd_mul_left _ _
  by_contra! h
  have em : M ≠ 8 := by
    rintro rfl
    have pp := hp.dvd_of_dvd_pow (show p ∣ 2^3 from (dvd_mul_right p q).trans div)
    have qq := hq.dvd_of_dvd_pow (show q ∣ 2^3 from (dvd_mul_left q p).trans div)
    exact ne (((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp pp).trans
      ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp qq).symm)
  have dg : A.gcd X ≤ 4 := by
    by_cases zero : M=0
    · have eq : (A:ℤ)+3*s*X+2=0 := by
        rw [zero] at hm
        push_cast at hm
        nlinarith only [hm]
      have d : (A.gcd X:ℤ) ∣ (2:ℤ) := by
        rw [show (2:ℤ) = -((A:ℤ)+3*s*X) by omega]
        exact dvd_neg.mpr (dvd_add (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left A X))
          (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right A X)) _))
      have : A.gcd X ∣ 2 := by exact_mod_cast d
      exact (Nat.le_of_dvd (by decide) this).trans (by decide)
    have l := low.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero zero) div)
    have d := Int.natAbs_dvd_natAbs.mpr (extract hs hn hm).2
    rw [Int.natAbs_natCast] at d
    exact (Nat.le_of_dvd (by omega) d).trans (by omega)
  have a := (Nat.le_of_dvd (Nat.pow_pos (Nat.gcd_pos_of_pos_right A (show 0 < X by omega))) small).trans
    (Nat.pow_le_pow_left dg 3)
  have le := Nat.mul_le_mul_right N h
  zify at hx a le
  have h₁ : (0:ℤ) ≤ A := by omega
  have h₂ : (X:ℤ)*A ≤ X*64 := mul_le_mul_of_nonneg_left a (by omega)
  rcases hs with rfl|rfl <;>
    nlinarith only [hx,a,h₁,h₂,hn,hm,le,sq_nonneg (A:ℤ),
      mul_le_mul_of_nonneg_right hx (show 0 ≤ (X:ℤ) by omega)]

private theorem split {X A D u : ℕ} (hu : 0 < u) (p : u^5 ∣ A) (q : A ∣ u*(A.gcd X)^2)
    (part : A.gcd X ∣ 2*(D*u^2)) : ∃ e : ℕ, A=u^5*e ∧ e ∣ 4*D^2 := by
  obtain ⟨e,he⟩ := p
  refine ⟨e,he,?_⟩
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hu (n:=5))
  rw [← he,show u^5*(4*D^2) = u*(2*(D*u^2))^2 by ring]
  exact q.trans (Nat.mul_dvd_mul_left u (pow_dvd_pow_of_dvd part 2))

theorem exclusion {X Y A L N M p q : ℕ} {s : ℤ} (hx : 999 ≤ X)
    (hs : s=1 ∨ s = -1) (back : X ∣ Y^2) (cube : X^3 = Y*A)
    (hn : (N:ℤ) = (X+s)*(X+2*s))
    (hm : (M:ℤ)*N = 4*((A:ℤ)+3*s*X+2)^2)
    (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (div : p*q ∣ M)
    (pair : p*q*N ≤ L^2) (prod : L*X.gcd Y < 2*Y) : False := by
  have low : 6 ≤ p*q := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact Nat.mul_le_mul hp.two_le (show 3≤q from hp.two_le.trans_lt h)
    · exact Nat.mul_le_mul (show 3≤p from hq.two_le.trans_lt h) hq.two_le
  have gt := ground hx hs cube hn hm hp hq ne div low
  let u := X/X.gcd Y
  obtain ⟨hu,x,dx,da,qa⟩ := drop (by omega) back cube
  obtain ⟨full,part⟩ := extract hs hn hm
  obtain ⟨D,hD⟩ := Nat.exists_eq_add_of_le gt.le
  subst M
  push_cast at full part hm
  rw [show (8+(D:ℤ))-8 = D by ring] at full part
  have ff : 4*A.gcd X ∣ D*N := by exact_mod_cast full
  have pp : A.gcd X ∣ 2*D := by exact_mod_cast part
  obtain ⟨ud,even⟩ := reduced hn hs dx da ff pp
  obtain ⟨r,hr⟩ := ud
  rw [mul_comm] at hr
  subst D
  have pos : 0 < r := Nat.pos_of_mul_pos_right (by unfold u;omega : 0 < r*u^2)
  have ev : 2 ∣ u → 2 ∣ r := by
    intro d
    exact Nat.dvd_of_mul_dvd_mul_right (Nat.pow_pos hu (n:=2)) (even d)
  have sl := slope hp hq ne pos ev ((dvd_mul_right p q).trans div) ((dvd_mul_left q p).trans div)
  have c := combined_cost (by omega) x cube pair prod
  obtain ⟨bu,bd⟩ := bounds (r:=r) hx hs hn (by simpa [u] using hm) c low pos sl
  obtain ⟨e,ae,de⟩ := split hu da qa pp
  have test := table hu bu pos bd de
  rw [← ae] at test
  exact no_root (M:=8+r*u^2) hx hs hn (by simpa [u] using hm) test

#print axioms exclusion
end ErdosWoods.Three.Benelux.Reverse.Edge
