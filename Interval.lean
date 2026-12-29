import Three.MeanScale.Main
import Large
import Three.BeneluxReverseRatios
import Three.BeneluxTightPowers
import Three.BeneluxReverseOuter
/-!
# The interval left by the three-term estimates

The lower endpoint concerns the larger start y.
The logarithmic and double-exponential bounds concern its centre y + 1.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2600
namespace ErdosWoods.Three
open Real

theorem ordered_interval {x y : ℕ} (lt : x < y)
    (inc : ∀ i < 3, (y+i).primeFactors ⊆ (x+i).primeFactors) :
    0 < x ∧ 2^56 < y ∧ log (y+1:ℕ) < (7:ℝ)/12 * 2^214723 ∧ y+1 < 2^(2^214723) := by
  have pos : 0 < x := by
    by_contra! hx
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show y+1 ≠ 1 by omega)
    have hit := Nat.dvd_of_mem_primeFactors (inc 1 (by decide)
      (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩))
    exact hp.not_dvd_one (by simpa [show x = 0 by omega] using hit)
  refine ⟨pos,?_,MeanScale.inclusion x y lt inc, MeanScale.natural x y lt inc⟩
  by_contra! hy
  have hd := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Threshold.divides lt inc)
  have low := radical_through_56 (pos.trans lt) hy
  change y ≤ Blocks.primes (Blocks.cubic (y+1)) at low
  exact (Nat.sub_lt (pos.trans lt) pos).not_ge (low.trans hd)

/-- The three-term assertion is equivalent to exclusion on this finite interval. -/
theorem ordered_interval_iff :
    (∀ x y : ℕ, (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) → x = y) ↔
      ∀ x y : ℕ, 0 < x → x < y → 2^56 < y → y+1 < 2^(2^214723) →
        ¬ (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) := by
  refine ⟨fun h x y _ lt _ _ same => lt.ne (h x y same), ?_⟩
  intro test
  have bad {x y : ℕ} (lt : x < y)
      (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) : False := by
    obtain ⟨pos,lower,_,upper⟩ := ordered_interval lt (fun i hi => (same i hi).symm.subset)
    exact test x y pos lt lower upper same
  intro x y same
  rcases lt_trichotomy x y with lt|eq|gt
  · exact (bad lt same).elim
  · exact eq
  · exact (bad gt fun i hi => (same i hi).symm).elim

/-- For a matching triple under the three fourth-power conditions,
the reverse exponents obey a strict inequality with no size hypothesis. -/
theorem fourth_reverse {x y p q r : ℕ} (lt : x < y)
    (inc : ∀ i < 3, (y+i).primeFactors ⊆ (x+i).primeFactors)
    (fwd : ∀ i < 3, y+i ∣ (x+i)^4)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (d : x ∣ y^p) (e : x+1 ∣ (y+1)^q) (f : x+2 ∣ (y+2)^r) :
    (1:ℚ)/(4*p-1) + (1:ℚ)/(4*q-1) + (1:ℚ)/(4*r-1) <
      if 2 ∣ y then (125:ℚ)/462 else 25/99 := by
  obtain ⟨hx,high,_⟩ := ordered_interval lt inc
  exact Benelux.Fourths.reverse_exponents hx lt high
    (fwd 0 (by decide)) (fwd 1 (by decide)) (fwd 2 (by decide)) hp hq hr d e f

/-- Simultaneous forward fourth powers and reverse cubes are impossible. -/
theorem no_fourth_cube {x y : ℕ} (lt : x < y)
    (inc : ∀ i < 3, (y+i).primeFactors ⊆ (x+i).primeFactors)
    (fwd : ∀ i < 3, y+i ∣ (x+i)^4)
    (back : ∀ i < 3, x+i ∣ (y+i)^3) : False := by
  obtain ⟨hx,high,_⟩ := ordered_interval lt inc
  have low := Benelux.Fourths.reverse_cubes hx lt
    (fwd 0 (by decide)) (fwd 1 (by decide)) (fwd 2 (by decide))
    (back 0 (by decide)) (back 1 (by decide)) (back 2 (by decide))
  exact (lt_trans high low).not_ge (Nat.pow_le_pow_right (by decide) (by decide))

/-- A forward square, fourth power and fifth power at distinct
positions preclude a common reverse tenth power. -/
theorem no_reverse_ten {x y i j k : ℕ} (lt : x < y)
    (inc : ∀ n < 3, (y+n).primeFactors ⊆ (x+n).primeFactors)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (quart : y+j ∣ (x+j)^4) (fifth : y+k ∣ (x+k)^5) :
    ¬ (x+i ∣ (y+i)^10 ∧ x+j ∣ (y+j)^10 ∧ x+k ∣ (y+k)^10) := by
  obtain ⟨hx,high,_⟩ := ordered_interval lt inc
  exact Benelux.Tight.reverse_10 hx lt (le_trans (by decide) high.le)
    hi hj hk ij jk ik sq quart fifth

/-- Under three reverse squares only the middle support equality is
needed to exclude simultaneous fourth powers at the endpoints. -/
theorem no_outer_fourths {x y : ℕ} (lt : x < y)
    (s₁ : (x+1).primeFactors = (y+1).primeFactors)
    (r₀ : x ∣ y^2) (r₁ : x+1 ∣ (y+1)^2) (r₂ : x+2 ∣ (y+2)^2) :
    ¬ (y ∣ x^4 ∧ y+2 ∣ (x+2)^4) := by
  intro caps
  have pos := Nat.pos_of_dvd_of_pos r₀ (Nat.pow_pos (by omega : 0 < y))
  have sub {a b : ℕ} (pa : 0 < a) (dvd : b ∣ a^4) : b.primeFactors ⊆ a.primeFactors := by
    intro p hp
    obtain ⟨pr,hit,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨pr,pr.dvd_of_dvd_pow (hit.trans dvd),pa.ne'⟩
  have inc : ∀ n < 3, (y+n).primeFactors ⊆ (x+n).primeFactors := by
    intro n hn
    rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with rfl|rfl|rfl
    · exact sub pos caps.1
    · exact s₁.symm.subset
    · exact sub (by omega) caps.2
  obtain ⟨_,high,_⟩ := ordered_interval lt inc
  exact Benelux.Reverse.outer_fourths pos lt high.le s₁ r₀ r₁ r₂ caps

#print axioms no_outer_fourths
#print axioms no_reverse_ten
#print axioms fourth_reverse
#print axioms no_fourth_cube

#print axioms ordered_interval
#print axioms ordered_interval_iff
end ErdosWoods.Three
