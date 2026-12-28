import Three.Residue.Sixth

/-!
# A recurrence for the even moments of the finite orbit sampler

Use the weighted variance bound for the next power and Cauchy–Schwarz
on the product of the previous power with the first power.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w357961 w357961.w080701 w903466 w080701.Lift
open scoped NNReal BigOperators
open private variance_price from Three.Residue.Sixth
open private change_one from Three.Residue.Fourth

private theorem power_difference {x y d : ℝ} (h : |x-y| ≤ d) (k : ℕ) :
    (x^(k+1)-y^(k+1))^2 ≤ (d * ((k:ℝ)+1))^2 * ((x^k)^2+(y^k)^2) := by
  have h₁ : |x^(k+1)-y^(k+1)| ≤ d * ((k:ℝ)+1) * max |x| |y| ^ k := by
    refine (abs_pow_sub_pow_le x y (k+1)).trans ?_
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    gcongr
  have h₂ : (max |x| |y| ^ k)^2 ≤ (x^k)^2+(y^k)^2 := by
    rcases le_total |x| |y| with hxy | hyx
    · rw [max_eq_right hxy,← abs_pow,sq_abs]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left hyx,← abs_pow,sq_abs]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  rw [sq_abs, mul_pow] at h₃
  exact h₃.trans (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))

private theorem product_mean {ι : Type} [Fintype ι] (F : ι → ℝ) (k : ℕ) :
    (𝔼 θ, (F θ)^(k+1))^2 ≤ (𝔼 θ, (F θ)^2) * 𝔼 θ, ((F θ)^k)^2 := by
  simpa only [←pow_succ'] using
    Finset.expect_mul_sq_le_sq_mul_sq Finset.univ F (fun θ => F θ ^ k)

variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X]
    [MulAction w328301 X] [IsIsometricSMul w328301 X] [SMulCommClass w328301 ℝ≥0 X]
    {u : X} {R : ℝ} {N : ℕ}

theorem orbit_next (S : Subgroup w328301) [Fintype S] (hu : w225675 u ≤ R) (hN : 0 < N)
    (k : ℕ) :
    (𝔼 θ : Fin N → S, (dist (w114542 (w341542 θ u) N) (w123375 S u) ^ (k+1))^2) ≤
      (1 + 4*((k:ℝ)+1)^2) * (R ^ 2 / N) *
        (𝔼 θ : Fin N → S, (dist (w114542 (w341542 θ u) N) (w123375 S u) ^ k)^2) := by
  let F := fun θ : Fin N → S => dist (w114542 (w341542 θ u) N) (w123375 S u)
  let c : ℝ := (2 * R / N * ((k:ℝ)+1))^2
  have v := variance_price (fun θ => (F θ)^(k+1)) (fun θ => ((F θ)^k)^2) c fun i x y e =>
    power_difference ((abs_dist_sub_le _ _ _).trans (change_one hu i x y e)) k
  have m : 𝔼 θ, (F θ)^2 ≤ R ^ 2 / N := w791886 S hu hN
  have p : 0 ≤ 𝔼 θ, ((F θ)^k)^2 := Finset.expect_nonneg fun _ _ => sq_nonneg _
  refine v.trans ?_
  calc
    _ ≤ R^2/N * (𝔼 θ, ((F θ)^k)^2) + N*c*(𝔼 θ, ((F θ)^k)^2) :=
      add_le_add_left ((product_mean F k).trans (mul_le_mul_of_nonneg_right m p)) _
    _ = _ := by
      change _ = _ * (𝔼 θ, ((F θ)^k)^2)
      rw [←add_mul]
      congr 1
      unfold c
      field_simp
      ring

theorem orbit_tenth (S : Subgroup w328301) [Fintype S] (hu : w225675 u ≤ R) (hN : 0 < N) :
    (𝔼 θ : Fin N → S, dist (w114542 (w341542 θ u) N) (w123375 S u) ^ 10) ≤
      2186145 * (R ^ 2 / N)^5 := by
  have a := orbit_next S hu hN 4
  have b := orbit_next S hu hN 3
  have c := orbit_sixth S hu hN
  norm_num only [←pow_mul,Nat.cast_ofNat,Nat.reduceAdd,Nat.reduceMul] at a b
  exact (a.trans (mul_le_mul_of_nonneg_left (b.trans
    (mul_le_mul_of_nonneg_left c (by positivity))) (by positivity))).trans_eq (by ring)

theorem orbit_twentyFour (S : Subgroup w328301) [Fintype S] (hu : w225675 u ≤ R)
    (hN : 0 < N) :
    (𝔼 θ : Fin N → S, dist (w114542 (w341542 θ u) N) (w123375 S u) ^ 24) ≤
      1000 ^ 12 * (R ^ 2 / N)^12 := by
  have bound (k : ℕ) (hk : k ≤ 12) :
      (𝔼 θ : Fin N → S, (dist (w114542 (w341542 θ u) N) (w123375 S u) ^ k)^2) ≤
        1000 ^ k * (R ^ 2 / N)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh : (k:ℝ) + 1 ≤ 12 := by exact_mod_cast hk
      have c : 1+4*((k:ℝ)+1)^2 ≤ 1000 :=
        (show 1+4*((k:ℝ)+1)^2 ≤ 1+4*(12:ℝ)^2 by gcongr).trans (by norm_num)
      refine (orbit_next S hu hN k).trans ?_
      refine (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)).trans ?_
      calc
        _ ≤ 1000 * (R ^ 2 / N) * (1000 ^ k * (R ^ 2 / N)^k) := by gcongr
        _ = _ := by ring
  simpa only [←pow_mul, Nat.reduceMul] using bound 12 le_rfl

theorem orbit_thirtyTwo (S : Subgroup w328301) [Fintype S] (hu : w225675 u ≤ R)
    (hN : 0 < N) :
    (𝔼 θ : Fin N → S, dist (w114542 (w341542 θ u) N) (w123375 S u) ^ 32) ≤
      2000 ^ 16 * (R ^ 2 / N)^16 := by
  have bound (k : ℕ) (hk : k ≤ 16) :
      (𝔼 θ : Fin N → S, (dist (w114542 (w341542 θ u) N) (w123375 S u) ^ k)^2) ≤
        2000 ^ k * (R ^ 2 / N)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh : (k:ℝ) + 1 ≤ 16 := by exact_mod_cast hk
      have c : 1+4*((k:ℝ)+1)^2 ≤ 2000 :=
        (show 1+4*((k:ℝ)+1)^2 ≤ 1+4*(16:ℝ)^2 by gcongr).trans (by norm_num)
      refine (orbit_next S hu hN k).trans ?_
      refine (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)).trans ?_
      calc
        _ ≤ 2000 * (R ^ 2 / N) * (2000 ^ k * (R ^ 2 / N)^k) := by gcongr
        _ = _ := by ring
  simpa only [←pow_mul, Nat.reduceMul] using bound 16 le_rfl

theorem orbit_fortyEight (S : Subgroup w328301) [Fintype S] (hu : w225675 u ≤ R)
    (hN : 0 < N) :
    (𝔼 θ : Fin N → S, dist (w114542 (w341542 θ u) N) (w123375 S u) ^ 48) ≤
      3000 ^ 24 * (R ^ 2 / N)^24 := by
  have bound (k : ℕ) (hk : k ≤ 24) :
      (𝔼 θ : Fin N → S, (dist (w114542 (w341542 θ u) N) (w123375 S u) ^ k)^2) ≤
        3000 ^ k * (R ^ 2 / N)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh : (k:ℝ) + 1 ≤ 24 := by exact_mod_cast hk
      have c : 1+4*((k:ℝ)+1)^2 ≤ 3000 :=
        (show 1+4*((k:ℝ)+1)^2 ≤ 1+4*(24:ℝ)^2 by gcongr).trans (by norm_num)
      refine (orbit_next S hu hN k).trans ?_
      refine (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)).trans ?_
      calc
        _ ≤ 3000 * (R ^ 2 / N) * (3000 ^ k * (R ^ 2 / N)^k) := by gcongr
        _ = _ := by ring
  simpa only [←pow_mul, Nat.reduceMul] using bound 24 le_rfl

theorem orbit_high (S : Subgroup w328301) [Fintype S] (hu : w225675 u ≤ R)
    (hN : 0 < N) :
    (𝔼 θ : Fin N → S, dist (w114542 (w341542 θ u) N) (w123375 S u) ^ 192) ≤
      40000 ^ 96 * (R ^ 2 / N)^96 := by
  have bound (k : ℕ) (hk : k ≤ 96) :
      (𝔼 θ : Fin N → S, (dist (w114542 (w341542 θ u) N) (w123375 S u) ^ k)^2) ≤
        40000 ^ k * (R ^ 2 / N)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh : (k:ℝ) + 1 ≤ 96 := by exact_mod_cast hk
      have c : 1+4*((k:ℝ)+1)^2 ≤ 40000 :=
        (show 1+4*((k:ℝ)+1)^2 ≤ 1+4*(96:ℝ)^2 by gcongr).trans (by norm_num)
      refine (orbit_next S hu hN k).trans ?_
      refine (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)).trans ?_
      calc
        _ ≤ 40000 * (R ^ 2 / N) * (40000 ^ k * (R ^ 2 / N)^k) := by gcongr
        _ = _ := by ring
  simpa only [←pow_mul, Nat.reduceMul] using bound 96 le_rfl

end ErdosWoods.Three.Residue
