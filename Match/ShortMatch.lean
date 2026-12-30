import Match.Relative

/-! # Matching triples below the first spectral cut -/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three
open Comparison.Four Comparison.Four.Spectral Real

private theorem supported_power {b n e : ℕ} (hn : 0 < n) (le : n ≤ 2^e)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ b) : n ∣ b^e := by
  induction e generalizing n with
  | zero =>
    rw [pow_zero] at le ⊢
    exact (show n = 1 by omega) ▸ dvd_rfl
  | succ e ih =>
    by_cases one : n = 1
    · rw [one]
      exact one_dvd _
    obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd one
    obtain ⟨m,eq⟩ := dv
    have hm : 0 < m := Nat.pos_of_mul_pos_left (eq ▸ hn)
    have upper : m ≤ 2^e := by
      have hm2 := Nat.mul_le_mul_right m hp.two_le
      rw [pow_succ] at le
      omega
    have div := ih hm upper (fun q hq hqm =>
      h q hq (hqm.trans (show m ∣ n by rw [eq]; exact dvd_mul_left ..)))
    rw [eq, pow_succ']
    exact Nat.mul_dvd_mul (h p hp ⟨m,eq⟩) div

private theorem table : ∀ x ∈ List.range 12, 0 < x →
    ∃ p ∈ [2,3,5,7,11], ∃ i ∈ [0,1],
      Nat.Prime p ∧ x+i ∣ p^4 ∧
        ∀ a : Fin 44, 2^30 ≤ p^a.val → ¬ (p^a.val+1) ∣ (x+i+1)^43 := by
  decide +kernel

variable {x y : ℕ}

theorem exclude_small (hx : 0 < x) (hl : 2^30 ≤ y) (hu : y+2 ≤ 2^43)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) :
    12 ≤ x := by
  by_contra! small
  obtain ⟨p, _, i, hi, hp, dv, row⟩ := table x (List.mem_range.mpr small) hx
  have l : i ≤ 1 := by simp at hi; omega
  have pull (j : ℕ) (hj : j < 3) (q : ℕ) (hq : q.Prime) (d : q ∣ y+j) : q ∣ x+j := by
    have mem := Nat.mem_primeFactors.mpr ⟨hq,d,by omega⟩
    rw [← same j hj] at mem
    exact (Nat.mem_primeFactors.mp mem).2.1
  have pow : y+i ∣ p^43 := by
    apply supported_power (by omega) (by omega)
    exact fun q hq d => hq.dvd_of_dvd_pow ((pull i (by omega) q hq d).trans dv)
  obtain ⟨a,ha,eq⟩ := (Nat.dvd_prime_pow hp).mp pow
  have next : y+i+1 ∣ (x+i+1)^43 := by
    rw [Nat.add_assoc,Nat.add_assoc]
    exact supported_power (by omega) (by omega) (pull (i+1) (by omega))
  rw [eq] at next
  exact row ⟨a,by omega⟩ (show 2^30 ≤ p^a by omega) next

theorem upper_end (hx : 0 < x) :
    log ((x*(x+2) : ℕ) : ℝ) ≤ 2 * log ((x:ℝ)+1) := by
  have b := log_le_log (by positivity)
    (by exact_mod_cast (show x*(x+2) ≤ (x+1)^2 by nlinarith) :
      ((x*(x+2) : ℕ):ℝ) ≤ ((x:ℝ)+1)^2)
  rwa [log_pow, Nat.cast_ofNat] at b

theorem short_match (analytic : SixInput Thousand.catalog) (hx : 0 < x) (hu : y < 3*2^72)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) :
    log ((y:ℝ)+1) ≤ 3.596992 * log ((x:ℝ)+1) + 20.345 := by
  rcases le_or_gt (3*2^41) y with h|h
  · have hy : 0 < y := by omega
    obtain ⟨central,all⟩ := same_radicals hx hy same
    have bound := short_bound analytic h
    rw [← central, ← all, log_split hx] at bound
    have a := log_rad_le (by omega : 0 < x+1)
    have b := (log_rad_le (by positivity : 0 < x*(x+2))).trans (upper_end hx)
    rw [Nat.cast_succ] at a
    have le := log_centre_cut hu
    norm_num only [Nat.cast_ofNat] at le
    linarith only [bound, a, b, le, log_two_lt_d9, log_three_lt_d9,
      repeated_nonneg 5 (y*(y+2)), repeated_nonneg 2 (y+1)]
  rcases le_or_gt (2^30) y with mid|mid
  · have low := exclude_small hx mid (by omega) same
    have z : (2:ℝ)^37 ≤ ((x:ℝ)+1)^10 :=
      le_trans (by norm_num : (2:ℝ)^37 ≤ 13^10)
        (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (by omega : 13 ≤ x+1)) _)
    have below := log_le_log (by positivity) z
    rw [log_pow, log_pow] at below
    have le := log_centre_cut h
    norm_num only [Nat.cast_ofNat] at le below
    linarith only [le,below,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9]
  have le := log_centre_cut (by omega : y < 3*2^30)
  have low := log_le_log (by norm_num : (0:ℝ)<2)
    (by exact_mod_cast (by omega : 2 ≤ x+1) : (2:ℝ) ≤ (x:ℝ)+1)
  norm_num only [Nat.cast_ofNat] at le
  linarith only [le,low,log_three_lt_d9,log_two_lt_d9]

end ErdosWoods.Three
