import Three.BeneluxHighQuotient
import Mathlib.Data.Nat.ModEq

/-!
# A gap between multipliers for a fixed center

If both excesses contain p^k, both center quotients contain at least p^(9+k).
Their doubled difference is the multiplier difference times X²−1.
Every power of p cancels past X²−1. For even X the extra factor two
also cancels. For odd X, p ≥ 3 already gives the uniform factor 1024.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux

private theorem center_quotient_power {X Y V p k : ℕ} (pr : p.Prime)
    (xp : 0<X) (yp : 0<Y) (v : Y=X*V) (dx : p∣X)
    (e : 1 < p^((tenExcess X Y).factorization p))
    (le : k ≤ (tenExcess X Y).factorization p) : p^(9+k) ∣ V := by
  have vp : 0<V := Nat.pos_of_mul_pos_left (v ▸ yp)
  have pos : 0 < (tenExcess X Y).factorization p :=
    Nat.pos_of_ne_zero (fun h => by rw [h,pow_zero] at e; omega)
  have px := pr.factorization_pos_of_dvd xp.ne' dx
  rw [tenExcess_factorization xp yp,v,Nat.factorization_mul xp.ne' vp.ne',
    Finsupp.add_apply] at pos le
  exact (pr.pow_dvd_iff_le_factorization vp.ne').mpr (by omega)

variable {p X Y₁ Y₂ V₁ V₂ s₁ s₂ : ℕ}
  (pr : p.Prime) (xp : 0<X) (y₁ : 0<Y₁) (y₂ : 0<Y₂)
  (v₁ : Y₁=X*V₁) (v₂ : Y₂=X*V₂) (dx : p∣X)
  (h₁ : 2≤s₁) (h₂ : 2≤s₂)
  (g₁ : 2*V₁+(s₁-2)=s₁*X^2) (g₂ : 2*V₂+(s₂-2)=s₂*X^2)
  (e₁ : 1 < p^((tenExcess X Y₁).factorization p))
  (e₂ : 1 < p^((tenExcess X Y₂).factorization p))

include pr xp y₁ y₂ v₁ v₂ dx h₁ h₂ g₁ g₂ e₁ e₂

private theorem gap_with_factor {F : ℕ} (lt : s₁<s₂) (two : F∣2) (fx : F∣X) :
    F*p^9*min (p^((tenExcess X Y₁).factorization p)) (p^((tenExcess X Y₂).factorization p)) ∣
      s₂-s₁ := by
  rw [←(pow_right_mono₀ pr.one_le).map_min,mul_assoc,←pow_add]
  let k := min ((tenExcess X Y₁).factorization p) ((tenExcess X Y₂).factorization p)
  let T := F*p^(9+k)
  have a : T∣2*V₁ := Nat.mul_dvd_mul two
    (center_quotient_power pr xp y₁ v₁ dx e₁ (min_le_left _ _))
  have b : T∣2*V₂ := Nat.mul_dvd_mul two
    (center_quotient_power pr xp y₂ v₂ dx e₂ (min_le_right _ _))
  have eq : 2*V₁ ≡ 2*V₂ [MOD T] :=
    (Nat.modEq_zero_iff_dvd.mpr a).trans (Nat.modEq_zero_iff_dvd.mpr b).symm
  have vp₁ : 0<V₁ := Nat.pos_of_mul_pos_left (v₁ ▸ y₁)
  have vp₂ : 0<V₂ := Nat.pos_of_mul_pos_left (v₂ ▸ y₂)
  rw [show 2*V₁=s₁*(X^2-1)+2 by rw [Nat.mul_sub,mul_one]; omega,
    show 2*V₂=s₂*(X^2-1)+2 by rw [Nat.mul_sub,mul_one]; omega] at eq
  have cop : X.Coprime (X^2-1) := by
    have t := (Nat.coprime_self_sub_right (show 1≤X^2 from Nat.pow_pos xp)).mpr
      (Nat.coprime_one_right _)
    exact t.of_dvd_left (dvd_pow_self X (by decide))
  have co : T.Coprime (X^2-1) :=
    (cop.of_dvd_left fx).mul_left ((cop.of_dvd_left dx).pow_left _)
  exact (Nat.modEq_iff_dvd' lt.le).mp (Nat.ModEq.cancel_right_of_coprime co.gcd_eq_one
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) eq))

theorem excess_gap_dvd (lt : s₁<s₂) :
    p^9*min (p^((tenExcess X Y₁).factorization p)) (p^((tenExcess X Y₂).factorization p)) ∣
      s₂-s₁ := by
  simpa only [one_mul] using gap_with_factor pr xp y₁ y₂ v₁ v₂ dx h₁ h₂ g₁ g₂ e₁ e₂ lt
    (one_dvd 2) (one_dvd X)

theorem excess_gap_even (lt : s₁<s₂) (ev : 2∣X) :
    2*p^9*min (p^((tenExcess X Y₁).factorization p)) (p^((tenExcess X Y₂).factorization p)) ∣
      s₂-s₁ :=
  gap_with_factor pr xp y₁ y₂ v₁ v₂ dx h₁ h₂ g₁ g₂ e₁ e₂ lt (dvd_refl _) ev

theorem excess_gap (lt : s₁<s₂) :
    1024*min (p^((tenExcess X Y₁).factorization p)) (p^((tenExcess X Y₂).factorization p)) ≤
      s₂-s₁ := by
  by_cases two : p=2
  · subst p
    exact Nat.le_of_dvd (Nat.sub_pos_of_lt lt)
      (excess_gap_even pr xp y₁ y₂ v₁ v₂ dx h₁ h₂ g₁ g₂ e₁ e₂ lt dx)
  have big : 1024≤p^9 := le_trans (by decide : 1024≤(3:ℕ)^9)
    (Nat.pow_le_pow_left (by have := pr.two_le; omega) _)
  exact (Nat.mul_le_mul_right _ big).trans (Nat.le_of_dvd (Nat.sub_pos_of_lt lt)
    (excess_gap_dvd pr xp y₁ y₂ v₁ v₂ dx h₁ h₂ g₁ g₂ e₁ e₂ lt))

theorem excess_gap_unique
    (b₁ : s₁ < 1024*min (p^((tenExcess X Y₁).factorization p))
      (p^((tenExcess X Y₂).factorization p)))
    (b₂ : s₂ < 1024*min (p^((tenExcess X Y₁).factorization p))
      (p^((tenExcess X Y₂).factorization p))) : Y₁=Y₂ := by
  rcases lt_trichotomy s₁ s₂ with lt|eq|lt
  · have := excess_gap pr xp y₁ y₂ v₁ v₂ dx h₁ h₂ g₁ g₂ e₁ e₂ lt
    omega
  · subst s₂
    rw [v₁,v₂,show V₁=V₂ by omega]
  have := excess_gap pr xp y₂ y₁ v₂ v₁ dx h₂ h₁ g₂ g₁ e₂ e₁ lt
  rw [min_comm] at this
  omega

#print axioms excess_gap_dvd
#print axioms excess_gap_even
#print axioms excess_gap
#print axioms excess_gap_unique

end ErdosWoods.Three.Benelux
