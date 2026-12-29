import Three.BeneluxTripleLoss
import Three.BeneluxTripleProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The cost of reverse divisibility

A prime gained from the smaller entry to the larger entry must occur
at least twice in the larger. A reverse cap on powers therefore pays
for that prime in addition to the nominal cost of the smaller entry.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reverse

theorem product {x y : ℕ} (hx : 0 < x) (lt : x < y) :
    x.gcd y * (x+1).gcd (y+1) * (x+2).gcd (y+2) < 2*y := by
  apply (triple_product hx lt).trans_le
  split <;> omega

/-- Any reverse power bound has a compulsory gain at one prime. -/
theorem gain {a b i n : ℕ} (ha : 0 < a) (lt : a < b)
    (same : a.primeFactors = b.primeFactors)
    (le : i ≤ n) (cap : a^i ∣ b^n) :
    ∃ p : ℕ, p.Prime ∧ p^2 ∣ b ∧ p^(n-i)*a^i ≤ (a.gcd b)^n := by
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
    exact Nat.le_of_dvd (Nat.pow_pos (Nat.gcd_pos_of_pos_left a hb))
      (weighted_loss_dvd hb le cap drop pa)

theorem reverse_square {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (same : a.primeFactors = b.primeFactors)
    (cap : a ∣ b^2) : 2*a ≤ (a.gcd b)^2 := by
  obtain ⟨p,hp,_,cost⟩ := gain ha lt same (by decide : 1 ≤ 2) (by simpa using cap)
  simpa using (Nat.mul_le_mul_right a hp.two_le).trans (by simpa using cost :
    p*a ≤ (a.gcd b)^2)

/-- Two distinct gained primes are needed at positions one or two apart. -/
theorem square_pair {a b d : ℕ} (ha : 0 < a) (lt : a < b)
    (hd : 0 < d) (hi : d ≤ 2)
    (s : a.primeFactors = b.primeFactors)
    (s' : (a+d).primeFactors = (b+d).primeFactors)
    (c : a ∣ b^2) (c' : a+d ∣ (b+d)^2) :
    6*a*(a+d) ≤ (a.gcd b * (a+d).gcd (b+d))^2 := by
  obtain ⟨p,hp,pb,hp'⟩ := gain ha lt s (by decide : 1 ≤ 2) (by simpa using c)
  obtain ⟨q,hq,qb,hq'⟩ := gain (by omega) (by omega) s' (by decide : 1 ≤ 2) (by simpa using c')
  have sep : p ≠ q := by
    rintro rfl
    have small := Nat.le_of_dvd hd ((Nat.dvd_add_iff_right pb).mpr qb)
    have big := Nat.pow_le_pow_left hp.two_le 2
    omega
  have high : 6 ≤ p*q := by
    have p2 := hp.two_le
    have q2 := hq.two_le
    rcases lt_or_gt_of_ne sep with h|h
    · exact Nat.mul_le_mul p2 (show 3 ≤ q by omega)
    · exact Nat.mul_le_mul (show 3 ≤ p by omega) q2
  rw [mul_pow]
  apply le_trans _ (Nat.mul_le_mul hp' hq')
  simpa only [show 2-1 = 1 from rfl, pow_one,mul_assoc,mul_left_comm,mul_comm] using
    Nat.mul_le_mul_right (a*(a+d)) high

/-- In the small-height range, a forward cube bound costs at least
four times its entry in the cube of its gcd, even when a divides b. -/
theorem cube {a b y : ℕ} (ha : 0 < a) (lt : a < b)
    (same : a.primeFactors = b.primeFactors)
    (cap : b ∣ a^3) (lo : y ≤ b) (hi : 4*y ≤ a^3) : 4*y ≤ (a.gcd b)^3 := by
  by_cases dvd : a ∣ b
  · rw [Nat.gcd_eq_left dvd]
    exact hi
  have h := weighted_loss ha lt same dvd (by decide : 1 ≤ 3) (by simpa using cap)
    (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  exact (Nat.mul_le_mul_left 4 lo).trans (by simpa using h)

/-- On one and the same column, a reverse square plus a forward
rational cap imply a multiplicative estimate in both entries. -/
theorem bidirectional {a b i n : ℕ} (ha : 0 < a)
    (back : a ∣ b^2) (le : i ≤ n) (cap : b^i ∣ a^n) :
    a^(n-i)*b^i ∣ (a.gcd b)^(n+(n-i)) := by
  let g := a.gcd b
  have pg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have ag : a ∣ g^2 := by
    unfold g
    rw [← Nat.pow_gcd_pow]
    exact Nat.dvd_gcd (dvd_pow_self _ (by decide)) back
  have share : a / g ∣ g := by
    apply Nat.dvd_of_mul_dvd_mul_left pg
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left a b),←sq]
  have cost := weighted_loss_dvd ha le cap (dvd_refl (a / g))
    (share.trans (Nat.gcd_dvd_right a b))
  have pay := Nat.mul_dvd_mul_left (g^(n-i)) cost
  rw [←mul_assoc, ←mul_pow, Nat.mul_div_cancel' (Nat.gcd_dvd_left a b), ←pow_add,
    Nat.add_comm (n-i)] at pay
  exact pay

#print axioms bidirectional
#print axioms gain
#print axioms reverse_square
#print axioms square_pair
#print axioms cube
end ErdosWoods.Three.Benelux.Reverse
