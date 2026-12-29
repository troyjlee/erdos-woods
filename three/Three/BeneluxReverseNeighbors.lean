import Three.BeneluxReverseCost
import Mathlib.Tactic.LinearCombination

/-!
# The neighboring quotient at an endpoint

For a cubic at X, reduce X³ = AY modulo the two neighboring gcds.
The polynomial T = A + 3sX + 2 interpolates the two residues for
offsets s and 2s. Their gcds are coprime. Thus 4T² is divisible by
the product of the two neighboring entries, even after charging one
prime gained at each of those entries.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reverse.Edge

private theorem column {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (same : a.primeFactors = b.primeFactors) (back : a ∣ b^2) :
    ∃ p : ℕ, p.Prime ∧ p^2 ∣ b ∧ p*a ∣ (a.gcd b)^2 := by
  have hb := ha.trans lt
  have ne : b / b.gcd a ≠ 1 := by
    intro h
    have u := Nat.mul_div_cancel' (Nat.gcd_dvd_left b a)
    rw [h, mul_one] at u
    exact lt.not_ge (Nat.le_of_dvd ha (u ▸ Nat.gcd_dvd_right b a))
  obtain ⟨p,hp,drop⟩ := Nat.exists_prime_and_dvd ne
  have pb := drop.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left b a))
  have mem := same.symm.subset (Nat.mem_primeFactors.mpr ⟨hp,pb,hb.ne'⟩)
  have pa := Nat.dvd_of_mem_primeFactors mem
  have pg := Nat.dvd_gcd pb pa
  refine ⟨p,hp,?_,?_⟩
  · simpa only [sq, Nat.mul_div_cancel' (Nat.gcd_dvd_left b a)] using mul_dvd_mul pg drop
  · rw [Nat.gcd_comm a b]
    simpa using weighted_loss_dvd hb (by decide : 1 ≤ 2) (by simpa using back) drop pa

private theorem interpolate {X Y U V A : ℕ} {s t : ℤ} (hs : s=1 ∨ s = -1)
    (ht : t=s ∨ t=2*s) (hu : (U:ℤ)=X+t) (hv : (V:ℤ)=Y+t)
    (eq : X^3=Y*A) :
    U.gcd V ∣ (2*((A:ℤ)+3*s*X+2)).natAbs := by
  have dx : (U.gcd V:ℤ) ∣ X+t := hu ▸ Int.ofNat_dvd.mpr (Nat.gcd_dvd_left U V)
  have dy : (U.gcd V:ℤ) ∣ Y+t := hv ▸ Int.ofNat_dvd.mpr (Nat.gcd_dvd_right U V)
  have d : (U.gcd V:ℤ) ∣ t*(t^2-A) := by
    rw [show t*(t^2-A) = ((X:ℤ)+t)*(X^2-t*X+t^2) - (Y+t)*A by
      zify at eq; linear_combination -eq]
    exact dvd_sub (dvd_mul_of_dvd_left dx _) (dvd_mul_of_dvd_left dy _)
  rw [←Int.natAbs_natCast (U.gcd V),Int.natAbs_dvd_natAbs]
  rcases ht with rfl|rfl
  · rw [show 2*((A:ℤ)+3*t*X+2) = 6*t*(X+t)-2*t*(t*(t^2-A)) by
      rcases hs with rfl|rfl <;> ring]
    exact dvd_sub (dvd_mul_of_dvd_right dx _) (dvd_mul_of_dvd_right d _)
  · rw [show 2*((A:ℤ)+3*s*X+2) = 6*s*(X+2*s)-s*(2*s*((2*s)^2-A)) by
      rcases hs with rfl|rfl <;> ring]
    exact dvd_sub (dvd_mul_of_dvd_right dx _) (dvd_mul_of_dvd_right d _)

theorem neighbors {X Y U V W Z A : ℕ} {s : ℤ} (hs : s=1 ∨ s = -1)
    (hu : (U:ℤ)=X+s) (hv : (V:ℤ)=Y+s)
    (hw : (W:ℤ)=X+2*s) (hz : (Z:ℤ)=Y+2*s)
    (eq : X^3=Y*A) (pu : 0 < U) (pw : 0 < W) (lt : X < Y)
    (su : U.primeFactors = V.primeFactors) (sw : W.primeFactors = Z.primeFactors)
    (ru : U ∣ V^2) (rw : W ∣ Z^2) :
    ∃ M p q : ℕ, (M:ℤ)*(U*W:ℕ) = 4*((A:ℤ)+3*s*X+2)^2 ∧
      p.Prime ∧ q.Prime ∧ p ≠ q ∧ p*q ∣ M ∧
      p*q*(U*W) ≤ (U.gcd V * W.gcd Z)^2 := by
  obtain ⟨p,hp,dp,cp⟩ := column pu (by omega) su ru
  obtain ⟨q,hq,dq,cq⟩ := column pw (by omega) sw rw
  have step : V+1=Z ∨ Z+1=V := by omega
  have cop : V.Coprime Z := by
    rcases step with h|h
    · rw [←h];simp
    · rw [←h,Nat.coprime_comm];simp
  have ne : p ≠ q := by
    rintro rfl
    exact hp.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd
      ((dvd_pow_self p (by decide : 2 ≠ 0)).trans dp)
      ((dvd_pow_self p (by decide : 2 ≠ 0)).trans dq))
  have cost : p*q*(U*W) ∣ (U.gcd V * W.gcd Z)^2 := by
    rw [mul_pow,mul_mul_mul_comm]
    exact mul_dvd_mul cp cq
  have dv := (cop.of_dvd (Nat.gcd_dvd_right U V) (Nat.gcd_dvd_right W Z)).mul_dvd_of_dvd_of_dvd
    (interpolate hs (.inl rfl) hu hv eq) (interpolate hs (.inr rfl) hw hz eq)
  obtain ⟨r,hr⟩ := cost.trans (pow_dvd_pow_of_dvd dv 2)
  refine ⟨p*q*r,p,q,?_,hp,hq,ne,dvd_mul_right _ _,Nat.le_of_dvd ?_ cost⟩
  · rw [←Int.natAbs_pow] at hr
    have aux := congrArg (fun v : ℕ => (v:ℤ)) hr
    rw [Int.natAbs_of_nonneg (sq_nonneg _)] at aux
    push_cast at aux ⊢
    linear_combination -aux
  · exact Nat.pow_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_left V pu)
      (Nat.gcd_pos_of_pos_left Z pw))

#print axioms neighbors
end ErdosWoods.Three.Benelux.Reverse.Edge
