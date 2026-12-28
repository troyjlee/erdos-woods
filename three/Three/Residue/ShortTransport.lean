import Three.Residue.ShortDual
import P.M32704

/-!
# Short-grid transport with a fourth-order target

Adapted from Project 11, P.M32704, under the Apache License 2.0.
-/

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w969710
open w357961 w357961.w080701 w903466
open w357961.w080701.v645675 (v272779 w501155)
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open w439130.E.w999802 (w875686)

open w625785

private theorem shortParameters {t u L K : ℝ} (ht : 10 ^ 6 ≤ t) (htu : t * u = 1) (hK : t ^ 5 / 256 ≤ K) (hK' : K ≤ t ^ 5 + 1)
    (hL : t ^ 20 / 2 ≤ L) : 0 < u ∧ u ≤ 1 ∧ 1/256 ≤ K * u ^ 5 ∧ 10 ^ 6 ≤ K ∧ 44 * K ≤ L * u ^ 3 ∧ 44 * K ≤ L * u := by
  have w038255 : (1 : ℝ) ≤ t := by linarith
  have hu0 : 0 < u := by nlinarith
  have hu1 : u ≤ 1 := by nlinarith
  have h7 : t ≤ t ^ 5 := by simpa using pow_le_pow_right₀ w038255 (show 1 ≤ 5 by norm_num)
  have h51 : t ^ 2 ≤ t ^ 5 := pow_le_pow_right₀ w038255 (by norm_num)
  have h52 : 256 * t ≤ t ^ 2 := by nlinarith
  have w754179 : t ≤ t ^ 12 := by simpa using pow_le_pow_right₀ w038255 (show 1 ≤ 12 by norm_num)
  have hKu : 1/256 ≤ K * u ^ 5 := by
    have := mul_le_mul_of_nonneg_right hK (pow_nonneg hu0.le 5)
    rw [div_mul_eq_mul_div, ← mul_pow, htu, one_pow] at this
    exact this
  have w643367 : 44 * K ≤ L * u ^ 3 := by
    have e : t ^ 20 * u ^ 3 = t ^ 5 * t ^ 12 := by
      rw [show t ^ 20 = t ^ 5 * t ^ 12 * t ^ 3 by ring, mul_assoc, ← mul_pow, htu, one_pow, mul_one]
    have := mul_le_mul_of_nonneg_right hL (pow_nonneg hu0.le 3)
    have w299581 : 88 * t ^ 5 ≤ t ^ 5 * t ^ 12 / 2 := by nlinarith
    nlinarith
  have hu3 : u ^ 3 ≤ u := by nlinarith [pow_pos hu0 2]
  have w262360 : 0 ≤ L := by nlinarith [pow_pos hu0 3]
  exact ⟨hu0, hu1, hKu, by linarith, w643367, w643367.trans (mul_le_mul_of_nonneg_left hu3 w262360)⟩

private theorem shortDistance {t u L K A B : ℝ} (ht : 0 < t) (hu : u = t⁻¹) (hKu : 1/256 ≤ K * u ^ 5) (hK : 0 ≤ K)
    (hL : 0 ≤ L) (hA : A ^ 2 ≤ 2 * (K / 2) * (2 * L ^ 2 * u ^ 4))
    (hB : B ^ 2 ≤ 2 * L ^ 2 * u ^ 2) :
    (2 + K / 2)⁻¹ * (A + B) ≤ 3 * L * (16 * (u ^ 4 / √t) + 255 * u ^ 6 + u ^ 6) := by
  have hu0 : 0 < u := hu ▸ inv_pos.2 ht
  have hs : (u ^ 4 / √t) ^ 2 = u ^ 9 := by
    rw [div_pow, Real.sq_sqrt ht.le, div_eq_mul_inv, ← hu]; ring
  have hs0 : 0 ≤ u ^ 4 / √t := by positivity
  set W := K / 2 with hW
  have w527015 : 1 / 512 ≤ W * u ^ 5 := by rw [hW]; linarith
  have w547309 : 0 ≤ W := by positivity
  have hA' : A ≤ (2 + W) * (48 * L * (u ^ 4 / √t)) := by
    refine w986281 (by positivity) (hA.trans ?_)
    rw [mul_pow, mul_pow, hs]
    have h1 : W ^ 2 ≤ (2 + W) ^ 2 := by nlinarith
    have h2 : 2 * W * (2 * L ^ 2 * u ^ 4) ≤ 2304 * L ^ 2 * u ^ 4 * (W * (W * u ^ 5)) := by
      have := mul_le_mul_of_nonneg_left w527015 (show 0 ≤ 2304 * L ^ 2 * u ^ 4 * W by positivity)
      nlinarith [sq_nonneg L, pow_pos hu0 4]
    have h3 : 2304 * L ^ 2 * u ^ 4 * (W * (W * u ^ 5)) = W ^ 2 * (48 * L) ^ 2 * u ^ 9 := by ring
    have h4 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (48 * L) ^ 2 * u ^ 9 by positivity)
    nlinarith
  have hB' : B ≤ (2 + W) * (768 * L * u ^ 6) := by
    refine w986281 (by positivity) (hB.trans ?_)
    have h1 : 1 / 262144 ≤ (W * u ^ 5) ^ 2 := by nlinarith
    have h2 : W ^ 2 ≤ (2 + W) ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 589824 * L ^ 2 * u ^ 2 by positivity)
    have h4 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 589824 * L ^ 2 * u ^ 12 by positivity)
    nlinarith [sq_nonneg L, pow_pos hu0 2]
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith

private theorem shortData {p n j : ℕ} {t η l : ℝ} (hR : w111917 p n t η l) (hj : j < n) :
    0 < t⁻¹ ∧ t⁻¹ ≤ 1 / 2 ∧ 1/256 ≤ (shortCount t : ℝ) * t⁻¹ ^ 5 ∧ 10 ^ 6 ≤ (shortCount t : ℝ) ∧
    44 * (shortCount t : ℝ) ≤ lo η l * t⁻¹ ^ 3 ∧ 44 * (shortCount t : ℝ) ≤ lo η l * t⁻¹ ∧ 0 ≤ lo η l ∧
    lo η l * t⁻¹ / 2 ≤ w771743 η l j ∧ w771743 η l j ≤ lo η l ∧ 0 ≤ w469999 η l ∧
    w469999 η l ≤ lo η l ^ 2 * v489123 η + lo η l ^ 2 * t⁻¹ ^ 4 ∧ w469999 η l ≤ 2 * (lo η l * t⁻¹) ^ 2 ∧
    v489123 η ≤ t⁻¹ ^ 2 ∧ shortCount t + 2 ≤ p := by
  have w247121 : v645675.w875043 η l := v645675.w247121 hR.par.w512593 hR.par.w173977 (by linarith [hR.par.w079641])
  have w217079 : (0 : ℝ) < t := by linarith [hR.w641148]
  have htu : t * t⁻¹ = 1 := mul_inv_cancel₀ w217079.ne'
  have w679507 : t ^ 5 / 256 ≤ (shortCount t : ℝ) := Nat.le_ceil _
  have w563712 : (shortCount t : ℝ) ≤ t ^ 5 + 1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ t ^ 5 / 256)).le.trans (by linarith [pow_pos w217079 5])
  have w039229 : t ^ 20 / 2 ≤ lo η l := le_trans (by linarith [hR.pow]) w247121.w406919
  obtain ⟨hu0, hu1, hKu, hK, hM3, hM⟩ := shortParameters hR.w641148 htu w679507 w563712 w039229
  have hu2 : t⁻¹ ≤ 1 / 2 := by nlinarith [hR.w641148]
  have hw0 : t⁻¹ ^ 2 / 2 ≤ v489123 η := by
    calc t⁻¹ ^ 2 / 2 = η / 2 := by rw [hR.width]
      _ ≤ v489123 η := w247121.w622578
  have hw1 : v489123 η ≤ t⁻¹ ^ 2 := by
    calc v489123 η ≤ η := w247121.w433810
      _ = t⁻¹ ^ 2 := hR.width
  have w262360 : 0 ≤ lo η l := by nlinarith [pow_pos hu0 3]
  have w880876 : t⁻¹ / 2 ≤ √((2 * j + 1) * v489123 η) := Real.le_sqrt_of_sq_le (by nlinarith [pow_pos hu0 2])
  have w735056 : √((2 * j + 1) * v489123 η) ≤ 1 := by
    refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
    have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have w268762 : 2 * (j : ℝ) + 1 ≤ 2 * t := by linarith [hR.order]
    have := mul_le_mul w268762 hw1 (by linarith) (by linarith)
    nlinarith
  have w305938 : lo η l * t⁻¹ / 2 ≤ w771743 η l j := by
    have := mul_le_mul_of_nonneg_left w880876 w262360
    rw [w771743]
    linarith
  have w988019 : w771743 η l j ≤ lo η l := by
    have := mul_le_mul_of_nonneg_left w735056 w262360
    rw [w771743]
    linarith
  have hD0 : 0 ≤ w469999 η l := by
    have : 0 ≤ v579514 η l - lo η l := by unfold v579514 lo; nlinarith [hR.par.w512593, hR.par.w079641]
    exact mul_nonneg w262360 this
  have w188873 : w469999 η l ≤ lo η l ^ 2 * v489123 η + lo η l ^ 2 * t⁻¹ ^ 4 := by
    have h₁ := mul_le_mul_of_nonneg_left w247121.len w262360
    have h₂ : η * v489123 η ≤ t⁻¹ ^ 4 := by
      have e : η * v489123 η = t⁻¹ ^ 2 * v489123 η := congrArg (· * v489123 η) hR.width
      rw [e]
      nlinarith [pow_pos hu0 2]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (lo η l))
    rw [w469999]
    nlinarith
  have hD : w469999 η l ≤ 2 * (lo η l * t⁻¹) ^ 2 := by
    have : lo η l ^ 2 * v489123 η ≤ lo η l ^ 2 * t⁻¹ ^ 2 := mul_le_mul_of_nonneg_left hw1 (sq_nonneg _)
    have : lo η l ^ 2 * t⁻¹ ^ 4 ≤ lo η l ^ 2 * t⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [pow_pos hu0 2]) (sq_nonneg _)
    nlinarith
  have w344882 : shortCount t + 2 ≤ p := by
    have w739633 : t ^ 5 ≤ t ^ 20 := pow_le_pow_right₀ (by linarith [hR.w641148]) (by norm_num)
    have h3 : (3 : ℝ) ≤ t ^ 5 := by linarith
    have : (shortCount t : ℝ) + 2 ≤ p := by linarith [hR.pow, hR.par.lp]
    exact_mod_cast this
  exact ⟨hu0, hu2, hKu, hK, hM3, hM, w262360, w305938, w988019, hD0, w188873, hD, hw1, w344882⟩

theorem shortTransport : ShortDual → w753329 → w895311 → w850933 → w267597 → ShortTransport := by
  intro hT hH w210011 w088221 w254772 p _ _ w103826 n j t η l S E₁ E₂ σ hR hF hj hE
  obtain ⟨hu0, hu2, hKu, hK, hM3, hM, w262360, w305938, w988019, hD0, w188873, hD, hw1, w344882⟩ := shortData hR hj
  have w217079 : (0 : ℝ) < t := by linarith [hR.w641148]
  have hu1 : t⁻¹ ≤ 1 := by linarith
  set ν := w771743 η l j with hν
  have w678936 : 2 ≤ ν := by nlinarith
  set q := v532100 S.T j E₁ E₂ with hq
  have w002935 := (w088221 S hR hj hE).1
  obtain ⟨γ, μ, hγ⟩ := hT hR w678936 w002935
  have w482674 : 3 / t = 3 * t⁻¹ := div_eq_mul_inv _ _
  have hμ : ν - 3 * t⁻¹ ≤ μ := by
    have := w572884 (q σ) (γ σ)
    rw [(w002935 σ).1, (hγ σ).1, dist_comm] at this
    linarith [(hγ σ).2.1]
  set a : Fin (shortCount t + 2) → S.W.M.F := fun v => v467792 v • q (v272779 _ v) with ha
  have w850081 : ∀ v, (a v).v463997 = 0 := fun v => by
    simp only [ha]
    rw [w560912.w064075, (w002935 _).2.1, mul_zero]
  have w220495 : ∀ v : Fin (shortCount t + 2),
      (if (v : ℕ) < 2 then ν - 6 * t⁻¹ else ν / 2 - 6 * t⁻¹) ≤ μ - dist (a v) (γ (v272779 _ v)) := by
    intro v
    have w630788 := hγ (v272779 _ v)
    have hqv := (w002935 (v272779 _ v)).1
    simp only [ha, v467792]
    split_ifs with w573381
    · rw [one_smul, dist_comm]
      linarith [w630788.2.1]
    · have hh := hH (γ (v272779 _ v)) (q (v272779 _ v)) (3 / t) ν (by rw [dist_comm]; exact w630788.2.1) (by linarith)
        (by rw [w630788.1]; linarith)
      rw [hqv, w630788.1] at hh
      have : (3 / t) ^ 2 / ν ≤ 6 * t⁻¹ := by
        rw [div_le_iff₀ (by linarith), w482674]
        nlinarith
      linarith
  have hsum : (2 + (shortCount t : ℝ) / 2) * ν - ((shortCount t : ℝ) + 2) * (6 * t⁻¹) ≤
      ∑ v, (μ - dist (a v) (γ (v272779 _ v))) := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun v _ => w220495 v)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have two := w210011 a (ν / 2) σ w344882 fun v w573381 => by
    simp only [ha, v467792, show ¬ (v : ℕ) < 2 by omega, ite_false]
    rw [w889675, (w002935 _).1]
    norm_num
    linarith
  have hV : a 0 ⊞₂ a 1 = q 0 ⊞₂ q (-1) := by simp [ha, v467792, v272779]
  rw [hV] at two
  set V := q 0 ⊞₂ q (-1) with w885043
  obtain ⟨w161318, w553822⟩ := w254772 S σ hR.par hF hj hE
  have w869904 : w225675 V ≤ 2 * ν := w342624 _ _ (by linarith) (w002935 0).1 (w002935 (-1)).1
  obtain ⟨h, hh⟩ : ∃ h, h = w512847 p (v272779 (shortCount t + 2)) a σ := ⟨_, rfl⟩
  rw [← hh] at two
  rw [← hh]
  have w240097 : w225675 h ≤ (2 + (shortCount t : ℝ) / 2) * ν := by
    have := w572884 h V
    linarith
  have hIq : w530770 h (γ σ) - w530770 h (q σ) ≤ w225675 h * (3 * t⁻¹) :=
    (w000746 h (γ σ) (q σ)).trans (mul_le_mul_of_nonneg_left (w482674 ▸ (hγ σ).2.1) (w603083 h))
  have w132038 := (hγ σ).2.2 a w850081
  rw [← hh] at w132038
  have hip := w988570 hu0 hu1 hK hM3 hM w305938 w988019 hD0 hD hμ hsum w132038 hIq w240097
  obtain ⟨W, hW⟩ : ∃ W : ℝ≥0, W = (shortCount t : ℝ≥0) / 2 := ⟨_, rfl⟩
  have hWr : (W : ℝ) = (shortCount t : ℝ) / 2 := by rw [hW]; push_cast; ring
  have w602375 : shortSum t = W + 2 := by rw [hW, shortSum, add_comm]
  have hA := w284132 h (q σ) V W
  rw [(w002935 σ).1, w161318, hWr] at hA
  have hA' : dist h (W • q σ ⊞₂ V) ^ 2 ≤ 2 * ((shortCount t : ℝ) / 2) * (2 * lo η l ^ 2 * t⁻¹ ^ 4) := by
    have e1 := mul_le_mul_of_nonneg_left hip (show 0 ≤ (shortCount t : ℝ) / 2 by positivity)
    have e2 : dist h V ^ 2 ≤ ((shortCount t : ℝ) / 2 * ν) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (by linarith) 2
    have w694113 := mul_le_mul_of_nonneg_left w188873 (show 0 ≤ (shortCount t : ℝ) / 2 by positivity)
    linarith
  have hB : dist V ((2 : ℝ≥0) • q σ) ^ 2 ≤ 2 * lo η l ^ 2 * t⁻¹ ^ 2 := by
    rw [w553822]
    linarith [mul_le_mul_of_nonneg_left hw1 (sq_nonneg (lo η l))]
  have w404670 : (0 : ℝ) < shortSum t := by rw [w602375]; push_cast; positivity
  have w236722 : ((shortSum t : ℝ≥0) : ℝ) = 2 + (shortCount t : ℝ) / 2 := by rw [w602375]; push_cast; rw [hWr]; ring
  have hdist : dist h (shortSum t • q σ) ≤ dist h (W • q σ ⊞₂ V) + dist V ((2 : ℝ≥0) • q σ) := by
    rw [w602375, ← w224828]
    refine (dist_triangle _ (W • q σ ⊞₂ V) _).trans (add_le_add le_rfl ?_)
    simpa using w933315 (W • q σ) V (W • q σ) ((2 : ℝ≥0) • q σ)
  calc dist ((shortSum t)⁻¹ • h) (q σ) = ((shortSum t)⁻¹ : ℝ≥0) * dist h (shortSum t • q σ) := by
        conv_lhs => rw [← inv_smul_smul₀ (NNReal.coe_pos.1 w404670).ne' (q σ)]
        rw [w903466.v039638]
    _ ≤ ((shortSum t)⁻¹ : ℝ≥0) * (dist h (W • q σ ⊞₂ V) + dist V ((2 : ℝ≥0) • q σ)) :=
        mul_le_mul_of_nonneg_left hdist (by positivity)
    _ ≤ 3 * lo η l * (shortTolerance t + t⁻¹ ^ 6) := by
        rw [NNReal.coe_inv, w236722, shortTolerance]
        exact shortDistance w217079 rfl hKu (by positivity) w262360 hA' hB


end w439130.E.w969710
