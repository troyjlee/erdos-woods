import Three.Levels.Context

/-!
# Precision and covariance checks

Adapted from Project 11, P.M28769, P.M33051 and P.M78325.
The only use of the height restriction here is t^7 ≤ J.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Levels
open w357961 w357961.w075803 w903466
open w357961.w075803.w700974 hiding v066965 w682037 w556548 w927159 w394330
open w439130 w439130.E w439130.E.w790156
open w439130.E.w790156.w178017
open w439130.E.w790156.w178017.w533961 (w326288)
open private w087914 w253142 from P.M28769
open private w758436 from P.M33051

theorem accuracy : AccuracyStep := by
  intro w364377 A d n W
  have hB := W.scales
  have hT := W.w647818
  have w513829 : (0 : ℝ) ≤ W.J := by linarith [hB.w310904]
  have hη := w684300 hT.w865349
  obtain ⟨𝒥, w117811, -⟩ := hT.w515110
  have hl : ∀ x ∈ W.Λ, 0 < x ∧ w080701.v579514 (v066965 W.t) x ≤ ((w682037 W.b W.t : ℕ) : ℝ) := fun x hx =>
    ⟨(hT.mem x hx).1, (hT.mem x hx).2.trans (by exact_mod_cast w790156.w894491)⟩
  refine ⟨?_, ?_⟩
  · intro P hP σ _ _ α γ a k w713276 ha hk
    obtain ⟨hc, h1, h2⟩ := w087914 w513829 hP
    obtain ⟨w226095, hζ⟩ := w117811 P h1 h2
    have w967363 : 2 * k + 8 ≤ (P : ℕ) := hk.trans hc
    have key := w364377 w713276 a ha k (P : ℕ) (A.res P) (v066965 W.t) W.Λ (𝒥 P h1 h2) ((w682037 W.b W.t : ℕ) : ℝ) w226095 hη.1 hη.2
      hl w967363
    rw [hζ]
    intro E N β χ s hE hN hβ hs
    refine le_trans ?_ (key E N β χ s hE hN hβ hs)
    have hpos : (0 : ℝ) < (⌈W.J ^ 10⌉₊ : ℝ) := by
      have : (0 : ℝ) < W.J ^ 10 := by have := hB.w310904; positivity
      exact this.trans_le (Nat.le_ceil _)
    have hnum : 0 ≤ 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 *
        ((w682037 W.b W.t : ℕ) : ℝ) ^ 2 := by positivity
    have w157548 : 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 *
        ((w682037 W.b W.t : ℕ) : ℝ) ^ 2 / ((P : ℕ) : ℝ) ≤ 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) *
        (W.Λ.card + 1) ^ 2 * ((w682037 W.b W.t : ℕ) : ℝ) ^ 2 / (⌈W.J ^ 10⌉₊ : ℝ) :=
      div_le_div_of_nonneg_left hnum hpos (by exact_mod_cast hc)
    have e : W.w832852 k (∑ q, (a q : ℝ)) = v066965 W.t * (n * w927159 W.t W.Λ) + 2 * (n : ℝ) * k *
        (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 * ((w682037 W.b W.t : ℕ) : ℝ) ^ 2 / (⌈W.J ^ 10⌉₊ : ℝ) := rfl
    rw [e]
    exact sub_le_sub_left (add_le_add le_rfl w157548) _
  · intro k s hk hs0 hs
    have ht : 11 * (n : ℝ) + 20 ≤ W.t := by linarith only [hB.w959163.2.1]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have w579674 : (20 : ℝ) ≤ W.t := by linarith
    have w400511 : W.t ^ 7 ≤ W.J :=
      le_trans (pow_le_pow_right₀ (by linarith) (by have := hB.w376248; omega)) hB.w845750
    have hL : 0 < W.t ^ W.b := by positivity
    have hsq := w608784 (θ := 1 / 2) (by norm_num) (by norm_num) hη.1 hη.2 hL
    have hcard : (W.Λ.card : ℝ) ≤ 2 * W.t ^ 2 := hT.card
    have hP : W.J ^ 10 ≤ (⌈W.J ^ 10⌉₊ : ℝ) := Nat.le_ceil _
    have := w253142 n k W.t W.J ((w682037 W.b W.t : ℕ) : ℝ) (W.t ^ W.b) (w927159 W.t W.Λ) W.Λ.card s
      (⌈W.J ^ 10⌉₊ : ℝ) hn (by linarith) w579674 hB.w310904 w400511 hL.le w790156.w894491 hsq (Nat.cast_nonneg _) hcard
      (Nat.cast_nonneg _) hk hs0 hs hP
    exact this

theorem counted : Counted := by
  intro A d n W P hP
  have w513829 : (0 : ℝ) ≤ W.J := by linarith [W.scales.w310904]
  obtain ⟨h, h'⟩ := w758436 w513829 hP
  obtain ⟨𝒥, w117811, -⟩ := W.w647818.w515110
  have eq := (w117811 P h h').2
  have B := W.w453731 P h h'
  refine ⟨?_, B.exact, fun E a hE => ?_, fun E a β hE => ?_⟩
  · rw [eq]
    exact w345776 (𝒥 P h h') (w682037 W.b W.t) (w684300 W.w647818.w865349) fun x hx =>
      ⟨(W.w647818.mem x hx).1, (W.w647818.mem x hx).2.trans (by exact_mod_cast w790156.w894491)⟩
  · refine (B.w305471 E a hE).trans (le_of_eq ?_)
    simp only [Lift.w721885]
    push_cast
    ring
  · rw [eq]
    exact (𝒥 P h h').unit E _ β hE

theorem covariance : Covariance := by
  intro A d n W
  have hB := W.scales
  have w426652 : (20 : ℝ) ≤ W.t := by
    have h := hB.w959163.2.1
    have : (0 : ℝ) ≤ 11 * (n : ℝ) := by positivity
    linarith
  have tpos : 0 < W.t := by linarith
  have w747348 : 1 ≤ W.b := by have := hB.w376248; omega
  have hη : v066965 W.t = (W.t ^ 2)⁻¹ := by
    show W.t⁻¹ ^ 2 = _
    rw [inv_pow]
  have w305939 : 0 < v066965 W.t := by rw [hη]; positivity
  have w830093 : v066965 W.t * W.t ^ 2 = 1 := by rw [hη]; field_simp
  have w625558 : (400 : ℝ) ≤ W.t ^ 2 := by nlinarith
  have w552169 : v066965 W.t ≤ 1 / 400 := by nlinarith [mul_le_mul_of_nonneg_left w625558 w305939.le]
  have w035484 : v066965 W.t < 1 / 4 := by linarith
  have w855689 : (20 : ℝ) ≤ W.t ^ W.b := by
    have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ W.t) w747348
    rw [pow_one] at this
    linarith
  have w643698 : 0 < W.t ^ W.b := by linarith
  have hs := w608784 (θ := 1 / 2) (η := v066965 W.t) (L := W.t ^ W.b) (by norm_num) (by norm_num)
    w305939 w035484 w643698
  have hmem := w193655 (θ := 1 / 2) (η := v066965 W.t) (L := W.t ^ W.b) (by norm_num) (by norm_num)
    w305939 w035484 w643698
  have hΛ : ∀ l ∈ W.Λ, 0 < l := fun l hl => by have := (hmem l hl).1; linarith
  have hX := w560388.w480668.w365669 w305939 w035484 hΛ
  have hk : w927159 W.t W.Λ = ∑ l ∈ w757148 (1 / 2) (v066965 W.t) (W.t ^ W.b),
      w080701.lo (v066965 W.t) l ^ 2 * w080701.v489123 (v066965 W.t) := rfl
  have w012985 : w560388.w262536 (v066965 W.t) W.Λ = w560388.w262536 (v066965 W.t)
      (w757148 (1 / 2) (v066965 W.t) (W.t ^ W.b)) := rfl
  rw [← hk] at hs
  replace hX : w927159 W.t W.Λ ≤ w560388.w262536 (v066965 W.t) W.Λ ∧
      w560388.w262536 (v066965 W.t) W.Λ ≤ (1 + v066965 W.t) ^ 2 * w927159 W.t W.Λ := hX
  have w069379 : W.t ^ W.b ≤ ((w682037 W.b W.t : ℕ) : ℝ) := w790156.w894491
  have w674931 : ((w682037 W.b W.t : ℕ) : ℝ) < W.t ^ W.b + 1 := Nat.ceil_lt_add_one w643698.le
  set L := W.t ^ W.b with hL
  set K := w927159 W.t W.Λ with hK
  set X := w560388.w262536 (v066965 W.t) W.Λ with w836095
  set η := v066965 W.t with w978582
  set lam := ((w682037 W.b W.t : ℕ) : ℝ) with w605702
  rw [abs_le] at hs
  obtain ⟨hs₁, hs₂⟩ := hs
  have w181896 : η * L ^ 2 ≤ L ^ 2 / 400 := by nlinarith [sq_nonneg L]
  have w855971 : 3 / 8 * L ^ 2 - 3 * η * L ^ 2 ≤ K := by nlinarith
  have w835452 : K ≤ (3 / 8 + 3 * η) * L ^ 2 := by nlinarith
  have w146188 : 0 ≤ lam := by positivity
  have w249061 : lam ^ 2 ≤ (L + 1) ^ 2 := by nlinarith
  have L1 : (L + 1) ^ 2 ≤ 441 / 400 * L ^ 2 := by nlinarith
  have one : lam ^ 2 / 3 ≤ K := by nlinarith
  have K0 : 0 ≤ K := le_trans (by positivity) one
  have w415079 : (1 + η) ^ 2 ≤ 1 + 3 * η := by nlinarith
  have three : X ≤ (1 + 3 / W.t ^ 2) * K := by
    have e : 3 / W.t ^ 2 = 3 * η := by
      show 3 / W.t ^ 2 = 3 * η
      rw [hη, div_eq_mul_inv]
    rw [e]
    exact hX.2.trans (mul_le_mul_of_nonneg_right w415079 K0)
  have four : X ≤ 2 / 5 * lam ^ 2 := by
    have a := mul_le_mul_of_nonneg_left w835452 (sq_nonneg (1 + η))
    have b := mul_le_mul_of_nonneg_right (w326288 w305939.le w552169) (sq_nonneg L)
    have c : L ^ 2 ≤ lam ^ 2 := by rw [sq, sq]; exact mul_le_mul w069379 w069379 w643698.le w146188
    have a' : (1 + η) ^ 2 * ((3 / 8 + 3 * η) * L ^ 2) = (1 + η) ^ 2 * (3 / 8 + 3 * η) * L ^ 2 := by ring
    linarith [hX.2]
  exact ⟨one, hX.1, three, four⟩

theorem covariance_sharp {b : ℕ} {t : ℝ} (hb : 2 ≤ b) (ht : 10000 ≤ t) :
    let Λ := w757148 (1 / 2) (v066965 t) (t ^ b)
    3749 / 10000 * ((w682037 b t : ℕ) : ℝ) ^ 2 ≤ w927159 t Λ ∧
      w927159 t Λ ≤ w560388.w262536 (v066965 t) Λ ∧
      w560388.w262536 (v066965 t) Λ ≤ (1 + 3 / t ^ 2) * w927159 t Λ ∧
      w560388.w262536 (v066965 t) Λ ≤ 3751 / 10000 * ((w682037 b t : ℕ) : ℝ) ^ 2 := by
  intro Λ
  have tpos : 0 < t := by linarith
  have hη : v066965 t = (t ^ 2)⁻¹ := by show t⁻¹ ^ 2 = _; rw [inv_pow]
  have hη0 : 0 < v066965 t := by rw [hη]; positivity
  have ht2 : (100000000 : ℝ) ≤ t ^ 2 := by nlinarith
  have hη_hi : v066965 t ≤ 1 / 100000000 := by
    have : v066965 t * t ^ 2 = 1 := by rw [hη]; field_simp
    nlinarith [mul_le_mul_of_nonneg_left ht2 hη0.le]
  have hη4 : v066965 t < 1 / 4 := by linarith
  have hLb : (100000000 : ℝ) ≤ t ^ b :=
    ht2.trans (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ t) hb)
  have hLpos : 0 < t ^ b := by linarith
  have hs := w608784 (θ := 1 / 2) (η := v066965 t) (L := t ^ b) (by norm_num) (by norm_num)
    hη0 hη4 hLpos
  have hmem := w193655 (θ := 1 / 2) (η := v066965 t) (L := t ^ b) (by norm_num) (by norm_num)
    hη0 hη4 hLpos
  have hΛ : ∀ l ∈ Λ, 0 < l := fun l hl => by have := (hmem l hl).1; linarith
  have hX := w560388.w480668.w365669 hη0 hη4 hΛ
  have hk : w927159 t Λ = ∑ l ∈ Λ,
      w080701.lo (v066965 t) l ^ 2 * w080701.v489123 (v066965 t) := rfl
  rw [← hk] at hs
  have hL_le : t ^ b ≤ ((w682037 b t : ℕ) : ℝ) := w790156.w894491
  have hlam_lt : ((w682037 b t : ℕ) : ℝ) < t ^ b + 1 := Nat.ceil_lt_add_one hLpos.le
  set L := t ^ b
  set K := w927159 t Λ
  set X := w560388.w262536 (v066965 t) Λ
  set η := v066965 t
  set lam := ((w682037 b t : ℕ) : ℝ)
  rw [abs_le] at hs
  obtain ⟨hs₁, hs₂⟩ := hs
  have hηL : η * L ^ 2 ≤ L ^ 2 / 100000000 := by nlinarith [sq_nonneg L]
  have hK_lo : (3 / 8 - 3 / 100000000) * L ^ 2 ≤ K := by nlinarith
  have hK_hi : K ≤ (3 / 8 + 3 / 100000000) * L ^ 2 := by nlinarith
  have hlam0 : 0 ≤ lam := by positivity
  have hlam_sq : lam ^ 2 ≤ (L + 1) ^ 2 := by nlinarith
  have hL1 : (L + 1) ^ 2 ≤ (1 + 3 / 100000000) * L ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hLb hLpos.le]
  have one : 3749 / 10000 * lam ^ 2 ≤ K := by nlinarith
  have hK0 : 0 ≤ K := le_trans (by positivity) one
  have h1η : (1 + η) ^ 2 ≤ 1 + 3 * η := by nlinarith
  have three : X ≤ (1 + 3 / t ^ 2) * K := by
    have e : 3 / t ^ 2 = 3 * η := by show 3 / t ^ 2 = 3 * η; rw [hη, div_eq_mul_inv]
    rw [e]
    exact hX.2.trans (mul_le_mul_of_nonneg_right h1η hK0)
  have four : X ≤ 3751 / 10000 * lam ^ 2 := by
    have h1η_num : (1 + η) ^ 2 ≤ 1 + 3 / 100000000 := by nlinarith
    have hc : L ^ 2 ≤ lam ^ 2 := by rw [sq, sq]; exact mul_le_mul hL_le hL_le hLpos.le hlam0
    have hX_L : X ≤ (1 + 3 / 100000000) * ((3 / 8 + 3 / 100000000) * L ^ 2) :=
      hX.2.trans (mul_le_mul h1η_num hK_hi hK0 (by norm_num))
    nlinarith
  exact ⟨one, hX.1, three, four⟩

end ErdosWoods.Three.Levels
