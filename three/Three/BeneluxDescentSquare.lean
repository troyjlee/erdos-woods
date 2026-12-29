import Three.BeneluxDescentBound

/-!
# A forced square divisor after compression

If the rising quotient exceeds the compressed difference, some
prime divides the quotient left over after paying the cubic gcd.
That prime already divides the common factor. Its square therefore
divides both the rising quotient and the compressed difference.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Descent
open Reduced Shared

theorem Centre.square {x y L W E : ℕ} (c : Centre x y L W E)
    (hx : 0 < x) (lt : x < y) (same : x.primeFactors = y.primeFactors)
    (ne : W ≠ E) (large : spread W E < high x y) :
    ∃ p : ℕ, p.Prime ∧ p ∣ x.gcd y ∧ p^2 ∣ high x y ∧ p^2 ∣ spread W E := by
  let A := keep x y
  have ad : A ∣ spread W E := by
    unfold A keep
    rw [c.compression hx]
    exact Nat.gcd_dvd_right _ _
  have aa : A ∣ high x y := Nat.gcd_dvd_left _ _
  obtain ⟨k,eq⟩ := aa
  have kn : k ≠ 1 := by
    intro e
    rw [e,mul_one] at eq
    have d := Nat.le_of_dvd (show 0<spread W E by unfold spread;omega) ad
    exact large.not_ge (eq.trans_le d)
  obtain ⟨p,pr,d⟩ := Nat.exists_prime_and_dvd kn
  have hr : p ∣ high x y := by rw [eq]; exact dvd_mul_of_dvd_right d _
  have py : p ∣ y := hr.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
  have px := Nat.dvd_of_mem_primeFactors
    (same.symm.subset (Nat.mem_primeFactors.mpr ⟨pr,py,(hx.trans lt).ne'⟩))
  have pg := Nat.dvd_gcd px py
  have pa : p ∣ A := Nat.dvd_gcd hr (pg.trans (dvd_pow_self _ (by decide : 2≠0)))
  have pp : p^2 ∣ high x y := by rw [eq,sq]; exact mul_dvd_mul pa d
  exact ⟨p,pr,pg,pp,(Nat.dvd_gcd pp (pow_dvd_pow_of_dvd pg 2)).trans ad⟩

theorem base_of_divides {a b : ℕ} (l : a ∣ b) (r : a+1 ∣ b+1) (ha : 0 < a) :
    base a b = 1 := by
  unfold base low
  rw [Nat.gcd_eq_left l,Nat.gcd_eq_left r,Nat.div_self ha,Nat.div_self (by omega),mul_one]

/-- When both original entries divide the larger ones, the reduced
exterior multiplier cannot be close to the exterior cofactor. -/
theorem upper_square_obstruction {a b : ℕ} (ha : 1 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (l : a ∣ b) (r : a+1 ∣ b+1) (bad : oddGcd a b < upperG a b) :
    ∃ p : ℕ, p.Prime ∧ p ∣ a+1 ∧ p^2 ∣ high (a+1) (b+1) ∧
      p^2 ∣ spread (upperLow a b) (gap a b / upperG a b) := by
  have c := upper_centre lt
  have ne := upper_ne (by omega) lt left right
  have one := base_of_divides l r (by omega)
  rw [one,one_mul] at c ne
  obtain ⟨p,pr,d,pp,e⟩ := c.square (by omega) (by omega) right ne (by
    have h := (steps lt).2
    rw [Nat.gcd_eq_left l] at h
    have hg := gap_pos lt
    have g := upper_factor a b
    have q := jump (oddGcd_coprime (by omega : 0<a))
      (oddGcd_coprime (by omega : 0<a+2)) bad
    change oddGcd a b + 2 ≤ upperG a b at q
    have f : upperG a b * upperLow a b = a+2 := part_mul _ _
    have h1 := Nat.mul_le_mul_right (upperLow a b) (show 2 ≤ upperG a b by omega)
    have h2 := Nat.mul_le_mul_right (gap a b / upperG a b) (show 2 ≤ upperG a b by omega)
    have h3 := Nat.le_mul_of_pos_right a hg
    have h4 := Nat.le_mul_of_pos_left (gap a b) (by omega : 0<a)
    have h5 := low_pos (b:=b+1) (by omega : 0<a+1)
    unfold spread
    omega)
  exact ⟨p,pr,d.trans (Nat.gcd_dvd_left _ _),pp,e⟩

#print axioms Centre.square
#print axioms upper_square_obstruction
end ErdosWoods.Three.Benelux.Descent
