import Three.MeanScale.Main
import Large
import Three.BeneluxReverseRatios
import Three.BeneluxTightPowers
import Three.BeneluxReverseOuter
import Three.BeneluxScoreFilter
import Three.BeneluxFifthWindow
import Three.BeneluxEvenNinth
import Three.BeneluxTurnMixed
import Three.BeneluxTurnWindow
import Three.BeneluxSixthCenter
import Three.BeneluxThirdCenter
import Three.BeneluxSeventhSpread
import Three.BeneluxSeventhPlusCenter
import Three.BeneluxSeventhBothCenter
import Three.BeneluxTraceTen
import Three.BeneluxEndsEight
import Three.BeneluxEndsNine
import Three.BeneluxEndsTen
import Three.BeneluxEndpointSeven
import Three.BeneluxEndpointEleven
import Three.BeneluxMassJumps
import Three.BeneluxRegularUniform
import Three.BeneluxTenthWindow
import Three.BeneluxTenthSupport
import Three.BeneluxCenterWindow
import Three.BeneluxPowerStrong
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

open Benelux.Shared in
/-- Restrictions on an ordered matching triple with all three divisibilities. -/
theorem dividing_interval {x y : ℕ} (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (div : ∀ i < 3, x+i ∣ y+i) :
    1000 ≤ x ∧ 2^56 < y ∧ y+1 < 2^(2^214723) ∧
    4 ≤ (x*(x+2)).primeFactors.card ∧ 6 ≤ (x*(x+1)*(x+2)).primeFactors.card ∧
    (∃ i<3, ∃ p : ℕ, p.Prime ∧ p∣x+i ∧ (if i=1 then 9 else 22)*(x+i).factorization p < (y+i).factorization p) ∧
    (¬ y∣x^7 ∧ ¬ y+2∣(x+2)^7) ∧
    (¬(y∣x^11 ∧ y+2∣(x+2)^11)) ∧
    (∃ i : ℕ, (i=0 ∨ i=2) ∧ ∃ p : ℕ, p.Prime ∧ p∣x+i ∧
      11*(x+i).factorization p < (y+i).factorization p) ∧
    (¬(y+1)^7 ∣ (x+1)^61) ∧
    (∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ 61*(x+1).factorization p < 7*(y+1).factorization p) ∧
    (2^268≤x+1 → ¬(y+1)^4∣(x+1)^35) ∧
    (2^5429≤x+1 → ¬(y+1)^9∣(x+1)^79) ∧
    ((x+1)^2 ∣ y+1 → ¬ y+1 ∣ (x+1)^9) ∧
    (∃ s : ℕ, 1155 ≤ s ∧ 2*(y-x)=x*(x+1)*(x+2)*s ∧
      3 ≤ (s+1).primeFactors.card ∧ (∀ p : ℕ, p.Prime → ∀ j : ℕ, s ≠ 2*(1+p^j)) ∧
      (y+1 ∣ (x+1)^10 →
        (x+1)^16 < 2^18*s^19 ∧ (x+1)^73 < 2^37*(y+1)^19 ∧ (y+1)^2 < 1025*(x+1)^15) ∧
      (y+1 ∣ (x+1)^10 → ¬y+1 ∣ (x+1)^9 →
        let N := if 2∣s then s/2-1 else s-2
        ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ 9*(x+1).factorization p < (y+1).factorization p ∧
          N.factorization p=2*(x+1).factorization p ∧ p^(4*N.factorization p)<N^3) ∧
      (y+1 ∣ (x+1)^9 →
        ((x+1)^4 < 4*s^3 ∧ (x+1)^13 < 33*(y+1)^3 ∧ (y+1)^3 < 33*(x+1)^17) ∧
        (128*(x+1)^8 < s^5 ∧ 4*(x+1)^23 < (y+1)^5 ∧ 4*(y+1)^5 < (x+1)^27) ∧
        (1024*(x+1)^22<s^13 ∧ (x+1)^61 < 8*(y+1)^13 ∧ (y+1)^13 < 8*(x+1)^69) ∧
        (32768*(x+1)^26<s^15 ∧ (x+1)^71 < (y+1)^15 ∧ (y+1)^15 < (x+1)^79) ∧
        ((x+1)^14<2^7*s^8 ∧ (x+1)^38<2^15*(y+1)^8 ∧ (y+1)^8<2^15*(x+1)^42) ∧
        (x+1<2^175*((y+1)^7/((y+1)^7).gcd ((x+1)^61))^8 ∧
          x+1<2^175*((x+1)^9/((x+1)^9).gcd ((y+1)^7))^8) ∧
        ((¬ y∣x^12) ∧ (¬ y+2∣(x+2)^12) ∧ ¬(y∣x^22 ∧ y+2∣(x+2)^22)) ∧
        (¬ (x+1)^9 ∣ (y+1)^7) ∧
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣x+1 ∧ q∣x+1 ∧
          61*(x+1).factorization p < 7*(y+1).factorization p ∧
          7*(y+1).factorization q < 9*(x+1).factorization q) ∧
        (2^268≤x+1 → ¬(x+1)^5∣(y+1)^4) ∧
        (2^5429≤x+1 → ¬(x+1)^11∣(y+1)^9) ∧
        (2∣x+1 → 2^297<x+1 ∧ (60∣x+1 ∨ 8∣x+1) ∧
          (¬y∣x^59) ∧ (¬y+2∣(x+2)^59) ∧ ¬(y∣x^118 ∧ y+2∣(x+2)^118)) ∧
        (2∣x+1 → ¬60∣x+1 → 6 ≤ (x+1).primeFactors.card ∧
          10 ≤ (x*(x+1)*(x+2)).primeFactors.card) ∧
        (2∣x+1 → ¬60∣x+1 → 8∣x+1 ∧ 2^799<x+1 ∧
          (¬y∣x^227) ∧ (¬y+2∣(x+2)^227) ∧ ¬(y∣x^454 ∧ y+2∣(x+2)^454)) ∧
        ((x+1)%2=1 → s%4=2 → 2^938<x+1 ∧
          ((x+1)%40=1 ∨ (x+1)%40=11 ∨ (x+1)%40=29 ∨ (x+1)%40=39) ∧
          (¬y∣x^215) ∧ (¬y+2∣(x+2)^215) ∧ ¬(y∣x^430 ∧ y+2∣(x+2)^430)) ∧
        (s%2=0 → 2^297<x+1 ∧ (¬y∣x^59) ∧ (¬y+2∣(x+2)^59) ∧ ¬(y∣x^118 ∧ y+2∣(x+2)^118)) ∧
        (s%2=0 → 2^67*(x+1)^130<s^67 ∧ (x+1)^331<(y+1)^67 ∧ (y+1)^67<(x+1)^339) ∧
        ((∀ p : ℕ, p.Prime → ¬p^4∣x+1) →
          ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ x+1 ∧ q ∣ x+1 ∧
            (y+1).factorization p=9*(x+1).factorization p ∧
            (y+1).factorization q=(x+1).factorization q) ∧
        (Even s → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ x+1 ∧ q ∣ x+1 ∧
          (y+1).factorization p=9*(x+1).factorization p ∧
          (y+1).factorization q=(x+1).factorization q))) ∧
    (∀ i j a b m n : ℕ, i<j → j<3 → y+i=(x+i)*a^m → y+j=(x+j)*b^n →
      Nat.Coprime 6 (m.gcd n) ∧ (64*(y-x) ≤ x^11 → m.Coprime n)) ∧
    ∀ i < 3, ∃ p : ℕ, p.Prime ∧ p ∣ x+i ∧
      (if i=1 then 8 else 7)*(x+i).factorization p < (y+i).factorization p := by
  obtain ⟨pos,lo,_,hi⟩ := ordered_interval lt (fun i h => (same i h).symm.subset)
  have l : x ∣ y := div 0 (by decide)
  have m := div 1 (by decide)
  have r := div 2 (by decide)
  have large := dividing_start pos lt same l m r
  have hx : 1 < x := lt_of_lt_of_le (by decide : 1 < 1000) large
  obtain ⟨s,bound,eq⟩ := dividing_gap_1155 hx lt same l m r
  refine ⟨large,lo,hi,dividing_four pos lt same l r,dividing_six_primes pos lt same l r,
    dividing_jump_22 lt same div, endpoint_seven lt same div, no_endpoint_elevenths lt same div,
    endpoint_jump_eleven lt same div,
    no_center_61 pos lt same l m r, center_jump_61 pos lt same l m r,
    no_center_35 pos lt same l m r, no_center_79 pos lt same l m r,
    Benelux.Dividing.center_nine_of_square pos lt same l m r,
    ⟨s,bound,eq,multiplier_three hx lt same l r eq,
    (fun _ => centre_not_power hx lt same l m r eq),
    Benelux.Dividing.Tenth.center_window pos lt same l m r eq,
    Benelux.Dividing.Tenth.middle_filter pos lt same l m r eq,
    fun cap => ⟨Benelux.Dividing.center_window pos lt same l m r eq cap,
      Benelux.Dividing.sharp_window pos lt same l m r eq cap,
      Benelux.Dividing.window13 pos lt same l m r eq cap,
      Benelux.Dividing.window15_tight pos lt same l m r eq cap,
      Benelux.Dividing.window16 pos lt same l m r eq cap, center_denominators pos lt same l m r cap,
      ninth_twelve pos lt same l m r cap, center_low_9 pos lt same l m r cap,
      center_separated_61 pos lt same l m r cap, center_low_5 pos lt same l m r cap,
      center_low_11 pos lt same l m r cap, (fun ev => even_center_297 pos lt same l m r ev cap),
      (fun ev => even_center_ten pos lt same l m r ev cap),
      (fun ev => even_center_799 pos lt same l m r ev cap),
      odd_center_938 pos lt same l m r cap eq,
      even_multiplier_jumps pos lt same l m r cap eq,
      even_multiplier_window pos lt same l m r cap eq,
      fourth_free_extremes pos lt same l m r cap,
      fun ev => center_extremes pos lt same l m r eq ev cap⟩⟩,
    fun _ _ _ _ _ _ => dividing_exponents pos lt same l m r,
    ?_⟩
  intro i hi
  by_cases mid : i=1
  · subst i
    exact dividing_jumps_eight pos lt same l m r 1 hi
  simpa only [mid,↓reduceIte] using dividing_jumps_seven lt same div i hi

#print axioms dividing_interval

open Benelux Benelux.Shared Benelux.Reduced in
/-- The score test after the small-gap, mixed fourth-power and dividing-triple exclusions. -/
theorem filtered_score_interval
    (test : ∀ a b : ℕ, 1 < a → a < b → 2^56 < b → b < 2^(2^214723) → 6 ∣ b-a →
      a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
      4 ≤ gap a b → (min (a.gcd b) ((a+1).gcd (b+1)))^4 < 32*gap a b ^4 →
      b+1 ≠ (a+1)^2 → ¬ (b ∣ a^3 ∧ b+1 ∣ (a+1)^3) →
      (a ∣ b → ¬ b+1 ∣ (a+1)^4) → (a+1 ∣ b+1 → ¬ b ∣ a^4) →
      (a ∣ b → a+1 ∣ b+1 → DividingCandidate a b ∨ DividingCandidate (a-1) (b-1)) →
      score (a+2) (b+2) ≤ score a b ∧ score (a-1) (b-1) ≤ score (a+1) (b+1)) :
    ∀ x y : ℕ, (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) → x = y := by
  have check {a b : ℕ} (ha : 1 < a) (lt : a < b) (low : 2^56 < b)
      (high : b < 2^(2^214723)) (six : 6 ∣ b-a)
      (left : a.primeFactors = b.primeFactors)
      (right : (a+1).primeFactors = (b+1).primeFactors)
      (full : a ∣ b → a+1 ∣ b+1 → DividingCandidate a b ∨ DividingCandidate (a-1) (b-1)) :
      score (a+2) (b+2) ≤ score a b ∧ score (a-1) (b-1) ≤ score (a+1) (b+1) := by
    by_contra bad
    obtain ⟨gd,cut,ne,cubes,f,g⟩ := score_failure ha lt six left right bad
    exact bad (test a b ha lt low high six left right gd cut ne cubes f g full)
  apply ordered_interval_iff.mpr
  intro x y hx lt low high same
  have a : x.primeFactors = y.primeFactors := same 0 (by decide)
  have b := same 1 (by decide)
  have c := same 2 (by decide)
  obtain ⟨p,pr,d⟩ := Nat.exists_prime_and_dvd ((show 1 < y from lt_of_le_of_lt (show 1 ≤ x from hx) lt).ne')
  have dd := Nat.dvd_of_mem_primeFactors (a.symm.subset
    (Nat.mem_primeFactors.mpr ⟨pr,d,(hx.trans lt).ne'⟩))
  have h := pr.one_lt.trans_le (Nat.le_of_dvd hx dd)
  have six := gap_six hx same
  rcases score_obstruction h lt same with l|r
  · apply l.not_ge
    refine (check h lt low ((Nat.lt_succ_self y).trans high) six a b ?_).1
    intro dx dm
    have dr := ((score_up_match_iff h lt a b dx).mp l).1
    exact .inl (dividing_candidate h lt same dx dm dr)
  apply r.not_ge
  have ds : 6 ∣ y+1-(x+1) := by rw [Nat.succ_sub_succ_eq_sub];exact six
  refine (check (Nat.succ_lt_succ hx) (Nat.succ_lt_succ lt)
    (low.trans (Nat.lt_succ_self y)) high ds b c ?_).2
  intro dm dr
  have dx := ((score_down_iff (Nat.succ_lt_succ hx) (Nat.succ_lt_succ lt) dr).mp r).1
  exact .inr (dividing_candidate h lt same dx dm dr)

#print axioms filtered_score_interval

private theorem old_filter {m D : ℕ} (cut : m^4 < 32*D^4) : m < 3*D := by
  by_contra! h
  have t := Nat.pow_le_pow_left h 4
  rw [mul_pow] at t
  omega

open Benelux Benelux.Shared Benelux.Reduced in
/-- Comparing two pairs of ordinary gcds suffices on the same interval. -/
theorem score_interval
    (test : ∀ a b : ℕ, 1 < a → a < b → 2^56 < b → b < 2^(2^214723) → 6 ∣ b-a →
      a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
      min (a.gcd b) ((a+1).gcd (b+1)) < 3*gap a b →
      b+1 ≠ (a+1)^2 → ¬ (b ∣ a^3 ∧ b+1 ∣ (a+1)^3) →
      (a ∣ b → a+1 ∣ b+1 → ¬ b ∣ a^4 ∧ ¬ b+1 ∣ (a+1)^4) →
      score (a+2) (b+2) ≤ score a b ∧ score (a-1) (b-1) ≤ score (a+1) (b+1)) :
    ∀ x y : ℕ, (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) → x = y := by
  apply filtered_score_interval
  intro a b ha lt low high six left right _ cut ne cubes f g _
  exact test a b ha lt low high six left right (old_filter cut) ne cubes
    (fun l r => ⟨g r,f l⟩)

#print axioms score_interval

open Benelux Benelux.Shared Benelux.Reduced in
/-- The size test with the cubic gcd need only be checked on explicitly bounded
pairs. Every condition on the pairs uses integer arithmetic. -/
theorem refined_size_interval
    (test : ∀ a b : ℕ, 1 < a → a < b → 2^56 < b → b < 2^(2^214723) → 6 ∣ b-a →
      a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
      min (a.gcd b) ((a+1).gcd (b+1)) < 3*gap a b →
      b+1 ≠ (a+1)^2 → ¬ (b ∣ a^3 ∧ b+1 ∣ (a+1)^3) →
      (a ∣ b → a+1 ∣ b+1 → ¬ b ∣ a^4 ∧ ¬ b+1 ∣ (a+1)^4) →
      17 * gap a b ^ 2 ≤
        min (coefficient b * (a.gcd b)^2 * refined (a+1) (b+1))
          (coefficient (b+1) * ((a+1).gcd (b+1))^2 * refined a b)) :
    ∀ x y : ℕ, (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) → x = y := by
  apply score_interval
  intro a b ha lt low high six left right gap ne cubes four
  exact score_of_refined ha lt left right (test a b ha lt low high six left right gap ne cubes four)

#print axioms refined_size_interval

open Benelux Benelux.Shared Benelux.Reduced in
/-- The relaxed size test need only be checked on explicitly bounded
pairs. Every condition on the pairs uses integer arithmetic. -/
theorem size_interval
    (test : ∀ a b : ℕ, 1 < a → a < b → 2^56 < b → b < 2^(2^214723) → 6 ∣ b-a →
      a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
      min (a.gcd b) ((a+1).gcd (b+1)) < 3*gap a b →
      b+1 ≠ (a+1)^2 → ¬ (b ∣ a^3 ∧ b+1 ∣ (a+1)^3) →
      (a ∣ b → a+1 ∣ b+1 → ¬ b ∣ a^4 ∧ ¬ b+1 ∣ (a+1)^4) →
      17 * gap a b ^ 2 ≤
        min (coefficient b * (a.gcd b)^2 * allowance (a+1) (b+1))
          (coefficient (b+1) * ((a+1).gcd (b+1))^2 * allowance a b)) :
    ∀ x y : ℕ, (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) → x = y := by
  apply refined_size_interval
  intro a b ha lt low high six left right gap ne cubes four
  exact refine_test (test a b ha lt low high six left right gap ne cubes four)

#print axioms size_interval

end ErdosWoods.Three
