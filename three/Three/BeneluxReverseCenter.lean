import Three.BeneluxReverseCenterCost
import Three.BeneluxTripleMixed

/-!
# Reverse squares at the two endpoints rule out a forward middle cube

The endpoint gcds both divide A−1. Their product therefore divides
2(A−1), and the two reverse squares give the exact integral quotient
4(A−1)² / ((x+1)²−1) used by the central height argument.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reverse
namespace Center

theorem quotient {x y A : ℕ} (ha : 1 ≤ A) (eq : (x+1)^3 = (y+1)*A)
    (back : x ∣ y^2) (back' : x+2 ∣ (y+2)^2) :
    x*(x+2) ∣ 4*(A-1)^2 := by
  have left : x.gcd y ∣ A-1 := by
    have sub : A-1 + 1 = A := Nat.sub_add_cancel ha
    have a : A-1 + y*A = x*(x^2+3*x+3) := by nlinarith only [sub,eq]
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_right x y) A)).mpr
    rw [a]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  have right : (x+2).gcd (y+2) ∣ A-1 := by
    have sub : A-1 + 1 = A := Nat.sub_add_cancel ha
    have a : A-1 + (x+2)*(x^2+x+1) = (y+2)*A := by nlinarith only [sub,eq]
    apply (Nat.dvd_add_iff_left
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_left (x+2) (y+2)) (x^2+x+1))).mpr
    rw [a]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  have two : (x.gcd y).gcd ((x+2).gcd (y+2)) ∣ 2 := by
    have a := (Nat.gcd_dvd_left (x.gcd y) ((x+2).gcd (y+2))).trans (Nat.gcd_dvd_left _ _)
    have b := (Nat.gcd_dvd_right (x.gcd y) ((x+2).gcd (y+2))).trans (Nat.gcd_dvd_left _ _)
    simpa using Nat.dvd_sub b a
  have d := mul_dvd_mul two (Nat.lcm_dvd left right)
  rw [Nat.gcd_mul_lcm] at d
  have h := pow_dvd_pow_of_dvd d 2
  rw [mul_pow,mul_pow,←Nat.pow_gcd_pow,←Nat.pow_gcd_pow] at h
  exact (mul_dvd_mul (Nat.dvd_gcd (dvd_pow_self x (by decide)) back)
    (Nat.dvd_gcd (dvd_pow_self (x+2) (by decide)) back')).trans h

private theorem pay {x y A : ℕ} (lt : x < y)
    (same : (x+1).primeFactors = (y+1).primeFactors)
    (ea : (x+1)^3 = (y+1)*A) (lo : 9 ≤ A) :
    9*(if 2 ∣ y then 2 else 1)^3*(y+1) ≤ (2*(x+1).gcd (y+1))^3 := by
  by_cases dvd : x+1 ∣ y+1
  · rw [Nat.gcd_eq_left dvd, mul_pow, ea]
    split <;> nlinarith only [Nat.mul_le_mul_left (y+1) lo, Nat.zero_le y]
  have cap : (y+1)^1 ∣ (x+1)^3 := ⟨A, by simpa using ea⟩
  have h (L : ℕ) := weighted_loss (L:=L) (show 0 < x+1 by omega) (show x+1 < y+1 by omega) same dvd
    (by decide : 1 ≤ 3) cap
  rw [mul_pow]
  split
  · rename_i even
    have odd : ∀ p ∈ (y+1).primeFactors, 3 ≤ p := by
      intro p hp
      have hlo := (Nat.prime_of_mem_primeFactors hp).two_le
      by_contra! bad
      have dv := Nat.dvd_of_mem_primeFactors hp
      rw [show p=2 by omega] at dv
      omega
    have hi := h 3 odd
    norm_num at hi ⊢
    omega
  · have hi := h 2 (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    norm_num at hi ⊢
    omega

theorem cube_large {x y : ℕ} (large : 512 ≤ x) (lt : x < y)
    (s₀ : x.primeFactors = y.primeFactors)
    (s₁ : (x+1).primeFactors = (y+1).primeFactors)
    (s₂ : (x+2).primeFactors = (y+2).primeFactors)
    (r₀ : x ∣ y^2) (r₂ : x+2 ∣ (y+2)^2) :
    ¬ y+1 ∣ (x+1)^3 := by
  have hx : 0 < x := by omega
  intro cap
  have miss := (Mixed.triple hx lt s₀ s₁ s₂).1
  have d : ¬ x ∣ y := fun h => miss h (cap.trans (pow_dvd_pow _ (by decide)))
  obtain ⟨A,ea⟩ := cap
  have ha : 1 < A := by
    by_contra! low
    rcases (show A=0 ∨ A=1 by omega) with h|h
    · rw [h,mul_zero] at ea
      exact (Nat.pow_pos (Nat.succ_pos x) (n:=3)).ne' ea
    · exact d ⟨x^2+3*x+3, by rw [h] at ea; nlinarith only [ea]⟩
  obtain ⟨m,em⟩ := quotient ha.le ea r₀ r₂
  have lo : 9 ≤ A := by
    by_contra! bad
    have mpos : 0 < m := by
      have pos := Nat.mul_pos (by decide : 0 < 4)
        (Nat.pow_pos (show 0 < A-1 by omega) (n:=2))
      rw [em] at pos
      exact Nat.pos_of_mul_pos_left pos
    have small := Nat.pow_le_pow_left (show A-1 ≤ 8 by omega) 2
    nlinarith only [em,small,Nat.mul_le_mul_left (x*(x+2)) mpos,large,Nat.zero_le (x^2)]
  have prod := triple_product hx lt
  rw [mul_right_comm] at prod
  have pair := square_pair hx lt (d:=2) (by decide) (by decide) s₀ s₂ r₀ r₂
  have p : 11*(x+1)^2 ≤ 2*(x.gcd y * (x+2).gcd (y+2))^2 := by nlinarith [pair]
  exact impossible (by omega) ha ea (by ring) em.symm p (pay lt s₁ ea lo)
    (prod.trans_le (Nat.mul_le_mul_left _ (Nat.le_succ y)))

#print axioms cube_large
end Center
end ErdosWoods.Three.Benelux.Reverse
