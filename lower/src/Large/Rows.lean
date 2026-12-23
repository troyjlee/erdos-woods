module

public import Grid.Comparison.ScreenWheel
public import Large.ScreenCompute

/-!
# Coverage of the exponent enumeration

For a fixed least radical `s`, the entry is a multiple `s*t`. Every prime
of `t` occurs in the computed list of factors of `s`. A successful `visit`
checks every such multiple through the endpoint. Running out of fuel is a
failed check, so no a priori estimate for the recursion depth is necessary.
-/

@[expose] public section
namespace ErdosWoods.Comparison.ThreeRange

open Four.Screen (Wheel radical_squarefree)

def cap : ℕ := 2^56 + 2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem small_list {p : ℕ} (hp : p.Prime) (hi : p ≤ 724) :
    p ∈ smallPrimes := by
  exact (by decide +kernel : ∀ p ≤ 724, Nat.Prime p → p ∈ smallPrimes) p hi hp

theorem row_factors (small_wheel : Wheel 724 tinyWheel) {s : ℕ} (sq : Squarefree s) (hs : s < 524289) :
    Nat.gcd (s / Nat.gcd s tinyWheel) tinyWheel = 1 ∧
    ∀ p ∈ s.primeFactors, p ∈ factors s := by
  let t := s / Nat.gcd s tinyWheel
  have ht : t ≠ 0 := by
    have : Nat.gcd s tinyWheel ≤ s := Nat.gcd_le_left _ sq.ne_zero.bot_lt
    exact (Nat.div_pos this (Nat.gcd_pos_of_pos_left _ sq.ne_zero.bot_lt)).ne'
  have split : t.primeFactors = s.primeFactors \ tinyWheel.primeFactors :=
    Nat.primeFactors_div_gcd sq small_wheel.sq.ne_zero
  have large {p : ℕ} (h : p ∈ t.primeFactors) : 725 ≤ p := by
    have hp := Nat.prime_of_mem_primeFactors h
    rw [split] at h
    by_contra lt
    exact (Finset.mem_sdiff.mp h).2 (Nat.mem_primeFactors.mpr
      ⟨hp, (small_wheel.mem _ hp).mpr (by omega), small_wheel.sq.ne_zero⟩)
  constructor
  · refine Nat.coprime_iff_gcd_eq_one.mp (Nat.coprime_of_dvd ?_)
    intro p hp hd hw
    have := large (Nat.mem_primeFactors.mpr ⟨hp,hd,ht⟩)
    have := (small_wheel.mem _ hp).mp hw
    omega
  intro p h
  have hp := Nat.prime_of_mem_primeFactors h
  have hd := Nat.dvd_of_mem_primeFactors h
  by_cases small : p ≤ 724
  · have hmem : p ∈ smallPrimes.filter (fun q => Nat.beq (s % q) 0) :=
      List.mem_filter.mpr ⟨small_list hp small, Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hd)⟩
    simp only [factors, Bool.cond_eq_ite]
    split
    · exact hmem
    · exact List.mem_cons_of_mem _ hmem
  have hpt : p ∈ t.primeFactors := by
    rw [split]
    exact Finset.mem_sdiff.mpr ⟨h, fun h' =>
      small ((small_wheel.mem _ hp).mp (Nat.dvd_of_mem_primeFactors h'))⟩
  have hdt := Nat.dvd_of_mem_primeFactors hpt
  have ne : t ≠ 1 := fun e => hp.not_dvd_one (e ▸ hdt)
  have pt : t.Prime := by
    by_contra np
    have hmin : t.minFac ∈ t.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime ne, Nat.minFac_dvd _, ht⟩
    have low := (Nat.pow_le_pow_left (large hmin) 2).trans (Nat.minFac_sq_le_self ht.bot_lt np)
    have high : t ≤ s := Nat.div_le_self _ _
    omega
  have eq := (Nat.prime_dvd_prime_iff_eq hp pt).mp hdt
  change p ∈ bif Nat.beq t 1 then _ else t :: _
  simp only [Bool.cond_eq_ite, Nat.beq_eq, ne, ite_false]
  exact List.mem_cons.mpr (Or.inl eq)

private theorem visit_sound {r s m : ℕ} {ps : List ℕ}
    (test : visit r s m ps = true) {t : ℕ} (ht : 0 < t)
    (hi : m*t ≤ cap) (sub : ∀ p : ℕ, p.Prime → p ∣ t → p ∈ ps) :
    screen s (m*t) = true := by
  induction r generalizing m t ps with
  | zero => simp [visit] at test
  | succ r ih =>
    have lo := (Nat.mul_le_mul_left m ht).trans hi
    rw [Nat.mul_one] at lo
    change (Nat.ble 72057594037927939 m || _) = true at test
    rw [Bool.or_eq_true, Nat.ble_eq] at test
    rcases test with beyond|test
    · exact False.elim ((by decide : ¬72057594037927939 ≤ cap) (beyond.trans lo))
    cases ps with
    | nil =>
      have eq : t = 1 := Nat.eq_one_iff_not_exists_prime_dvd.mpr
        (fun p hp hd => List.not_mem_nil (sub p hp hd))
      rw [eq, Nat.mul_one]
      exact test
    | cons p qs =>
      change (visit r s m qs && visit r s (m*p) (p::qs)) = true at test
      obtain ⟨left, right⟩ := Bool.and_eq_true _ _ |>.mp test
      by_cases d : p ∣ t
      · obtain ⟨u, eq⟩ := d
        rw [eq, ← Nat.mul_assoc] at hi ⊢
        refine ih right (Nat.pos_of_ne_zero (fun h => ?_)) hi ?_
        · simp [h] at eq
          omega
        · intro q hq hqu
          exact sub q hq (eq.symm ▸ dvd_mul_of_dvd_right hqu p)
      · refine ih left ht hi ?_
        intro q hq hqt
        exact (List.mem_cons.mp (sub q hq hqt)).resolve_left (fun eq => d (eq ▸ hqt))

theorem Checked.screened (checked : Checked 2 524289) (tiny : Wheel 724 tinyWheel)
    {m : ℕ} (hm : 0 < m)
    (hi : m ≤ cap) (lo : 2 ≤ rad m) (hs : rad m < 524289) :
    screen (rad m) m = true := by
  obtain ⟨cop, factors'⟩ := row_factors tiny (radical_squarefree m) hs
  have test := checked (rad m) lo hs
  simp only [row, cop, Nat.beq_refl, Bool.not_true, Bool.false_or] at test
  have hd : rad m ∣ m := Nat.prod_primeFactors_dvd _
  obtain ⟨t, eq⟩ := hd
  have ht : 0 < t := Nat.pos_of_ne_zero (fun e => by simp [e] at eq; omega)
  have bd : rad m * t ≤ cap := eq ▸ hi
  have result := visit_sound test ht bd (fun p hp hd => factors' p (by
    rw [primeFactors_rad]
    exact Nat.mem_primeFactors.mpr ⟨hp, eq.symm ▸ dvd_mul_of_dvd_right hd _, hm.ne'⟩))
  rwa [← eq] at result

end ErdosWoods.Comparison.ThreeRange
