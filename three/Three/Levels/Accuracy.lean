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
open w439130.E.w790156.Single
open w439130.E.w790156.w178017
open private w087914 from P.M28769
open private w758436 from P.M33051

/-- The centre 7071/10000 puts the variance within 1/10000 of 3/8,
including the effect of rounding the level parameter. -/
theorem covarianceTight {A : v746865} {d : v622112 A} {n : ℕ} (W : Lift d n) :
    3749/10000 * ((w682037 W.b W.t : ℕ) : ℝ)^2 ≤ w927159 W.t W.Λ ∧
    w927159 W.t W.Λ ≤ w560388.w262536 (v066965 W.t) W.Λ ∧
    w560388.w262536 (v066965 W.t) W.Λ ≤ (1 + 3 / W.t ^ 2) * w927159 W.t W.Λ ∧
    w560388.w262536 (v066965 W.t) W.Λ ≤ 3751/10000 * ((w682037 W.b W.t : ℕ) : ℝ)^2 := by
  have hB := W.scales
  have w426652 : (100 : ℝ) ≤ W.t := by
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
  have w625558 : (10000 : ℝ) ≤ W.t ^ 2 := by nlinarith
  have w552169 : v066965 W.t ≤ 1 / 10000 := by nlinarith [mul_le_mul_of_nonneg_left w625558 w305939.le]
  have w035484 : v066965 W.t < 1 / 4 := by linarith
  have w855689 : (100 : ℝ) ≤ W.t ^ W.b := by
    have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ W.t) w747348
    rw [pow_one] at this
    linarith
  have w643698 : 0 < W.t ^ W.b := by linarith
  have hΛ : ∀ l ∈ W.Λ, 0 < l := fun l hl => (W.w647818.mem l hl).1
  have hX := w560388.w480668.w365669 w305939 w035484 hΛ
  have variance : w560388.w262536 (v066965 W.t) W.Λ =
      (3 / 4 + 3 * v066965 W.t / 32) * (49999041 / 100000000) * (W.t ^ W.b) ^ 2 := by
    simp only [Lift.Λ,band,w560388.w262536,Finset.sum_singleton,w080701.lo,
      w080701.v579514,pow_succ W.t W.b,hη]
    field_simp
    ring
  replace hX : w927159 W.t W.Λ ≤ w560388.w262536 (v066965 W.t) W.Λ ∧
      w560388.w262536 (v066965 W.t) W.Λ ≤ (1 + v066965 W.t) ^ 2 * w927159 W.t W.Λ := hX
  have w069379 : W.t ^ W.b ≤ ((w682037 W.b W.t : ℕ) : ℝ) := w790156.w894491
  have w674931 : ((w682037 W.b W.t : ℕ) : ℝ) < W.t ^ W.b + 1 := Nat.ceil_lt_add_one w643698.le
  set L := W.t ^ W.b with hL
  set K := w927159 W.t W.Λ with hK
  set X := w560388.w262536 (v066965 W.t) W.Λ with w836095
  set η := v066965 W.t with w978582
  set lam := ((w682037 W.b W.t : ℕ) : ℝ) with w605702
  have ηsmall : η * L ^ 2 ≤ L ^ 2 / 10000 := by nlinarith [sq_nonneg L]
  have low : 37499 / 100000 * L ^ 2 ≤ X := by
    rw [variance]
    nlinarith only [mul_nonneg w305939.le (sq_nonneg L)]
  have high : X ≤ 3751 / 10000 * L ^ 2 := by
    rw [variance]
    nlinarith only [ηsmall,sq_nonneg L]
  have w146188 : 0 ≤ lam := by positivity
  have w249061 : lam ^ 2 ≤ (L + 1) ^ 2 := by nlinarith
  have Lbig : 1000000 ≤ L := by
    calc
      _ ≤ W.t ^ 3 := by nlinarith only [pow_le_pow_left₀ (by norm_num) w426652 3]
      _ ≤ L := pow_le_pow_right₀ (by linarith only [w426652]) (by have := hB.w376248; omega)
  have L1 : (L + 1) ^ 2 ≤ 1000003 / 1000000 * L ^ 2 := by
    nlinarith only [Lbig, sq_nonneg (L-1000000)]
  have K1 : 0 ≤ K := nonneg_of_mul_nonneg_right
    ((le_trans (by positivity) low).trans hX.2) (by positivity)
  have factor : (1 + η) ^ 2 ≤ 1000201 / 1000000 := by nlinarith only [w552169,w305939]
  have one : 3749/10000 * lam ^ 2 ≤ K := by
    linarith only [w249061,L1,low,hX.2,mul_le_mul_of_nonneg_right factor K1,sq_nonneg L]
  have K0 : 0 ≤ K := le_trans (by positivity) one
  have w415079 : (1 + η) ^ 2 ≤ 1 + 3 * η := by nlinarith
  have three : X ≤ (1 + 3 / W.t ^ 2) * K := by
    have e : 3 / W.t ^ 2 = 3 * η := by
      show 3 / W.t ^ 2 = 3 * η
      rw [hη, div_eq_mul_inv]
    rw [e]
    exact hX.2.trans (mul_le_mul_of_nonneg_right w415079 K0)
  have four : X ≤ 3751 / 10000 * lam ^ 2 := by
    nlinarith only [high,pow_le_pow_left₀ w643698.le w069379 2,sq_nonneg L]
  exact ⟨one, hX.1, three, four⟩

theorem covariance : Covariance := by
  intro A d n W
  obtain ⟨lo, mid, ratio, hi⟩ := covarianceTight W
  refine ⟨le_trans ?_ lo, mid, ratio, hi.trans ?_⟩
  · nlinarith only [sq_nonneg (((w682037 W.b W.t : ℕ) : ℝ))]
  · exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)


/-- Only the second term of the accuracy estimate uses the larger frequency.
The prime is at least the tenth power of the height. -/
private theorem secondary {k n t s J L : ℝ} (ht : 20 ≤ t) (hJ : t ^ 7 ≤ J)
    (hn : 0 ≤ n) (hn' : n ≤ t) (_hk : 0 ≤ k) (hk' : k ≤ J) (hs : 0 ≤ s) (hs' : s ≤ J) :
    2 * n * k * (2 + 2 * n + n * s) * (1+1)^2 * (t * L)^2 / ⌈J ^ 10⌉₊ ≤
    n * L^2 / (10 * t^2) := by
  have tJ : t ≤ J := le_trans (le_self_pow₀ (by linarith) (by decide)) hJ
  have nJ := hn'.trans tJ
  have j0 : 0 < J := by linarith
  have j1 : 1 ≤ J := by linarith
  have small : 2 + 2 * n + n * s ≤ 5 * J^2 := by
    nlinarith only [nJ,j1,mul_le_mul nJ hs' hs j0.le,sq_nonneg (J-1)]
  have g : 400 ≤ J^3 := by nlinarith [pow_le_pow_left₀ (by norm_num) (show 20 ≤ J by linarith) 3]
  have endp : J^10 ≤ (⌈J^10⌉₊:ℝ) := Nat.le_ceil _
  have top : 0 < (⌈J^10⌉₊:ℝ) := lt_of_lt_of_le (by positivity) endp
  rw [div_le_div_iff₀ top (by positivity)]
  calc
    _ ≤ 2 * n * J * (5 * J^2) * (1+1)^2 * (t * L)^2 * (10 * t^2) := by gcongr
    _ = n * L^2 * (J^3 * (400 * t^4)) := by ring
    _ ≤ n * L^2 * (J^3 * (J^3 * J^4)) := by gcongr
    _ = n * L^2 * J^10 := by ring
    _ ≤ _ := by gcongr

theorem accuracy : AccuracyStep := by
  intro w364377 A d n W
  have hB := W.scales
  have hT := W.w647818
  have w513829 : (0 : ℝ) ≤ W.J := by linarith [hB.w310904]
  have hη := w684300 hT.w865349
  obtain ⟨𝒥, w117811, -⟩ := hT.w515110
  have hl : ∀ x ∈ W.Λ, 0 < x ∧ w080701.v579514 (v066965 W.t) x ≤ (cap W.b W.t : ℝ) := fun x hx =>
    ⟨(hT.mem x hx).1, (hT.mem x hx).2.trans (cap_ge (by linarith [W.w647818.w865349]))⟩
  refine ⟨?_, ?_⟩
  · intro P hP σ _ _ α γ a k w713276 ha hk
    obtain ⟨hc, h1, h2⟩ := w087914 w513829 hP
    obtain ⟨w226095, hζ⟩ := w117811 P h1 h2
    have w967363 : 2 * k + 8 ≤ (P : ℕ) := hk.trans hc
    have key := w364377 w713276 a ha k (P : ℕ) (A.res P) (v066965 W.t) W.Λ (𝒥 P h1 h2) (cap W.b W.t : ℝ) w226095 hη.1 hη.2
      hl w967363
    rw [hζ]
    intro E N β χ s hE hN hβ hs
    refine le_trans ?_ (key E N β χ s hE hN hβ hs)
    have hpos : (0 : ℝ) < (⌈W.J ^ 10⌉₊ : ℝ) := by
      have : (0 : ℝ) < W.J ^ 10 := by have := hB.w310904; positivity
      exact this.trans_le (Nat.le_ceil _)
    have hnum : 0 ≤ 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 *
        (cap W.b W.t : ℝ) ^ 2 := by positivity
    have w157548 : 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 *
        (cap W.b W.t : ℝ) ^ 2 / ((P : ℕ) : ℝ) ≤ 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) *
        (W.Λ.card + 1) ^ 2 * (cap W.b W.t : ℝ) ^ 2 / (⌈W.J ^ 10⌉₊ : ℝ) :=
      div_le_div_of_nonneg_left hnum hpos (by exact_mod_cast hc)
    have e : W.w832852 k (∑ q, (a q : ℝ)) = v066965 W.t * (n * w927159 W.t W.Λ) + 2 * (n : ℝ) * k *
        (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 * (cap W.b W.t : ℝ) ^ 2 / (⌈W.J ^ 10⌉₊ : ℝ) := rfl
    rw [e]
    exact sub_le_sub_left (add_le_add le_rfl w157548) _
  · intro k s hk hs0 hs
    have ht : 11 * (n : ℝ) + 20 ≤ W.t := by linarith only [hB.w959163.2.1]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have w579674 : (20 : ℝ) ≤ W.t := by linarith
    have w400511 : W.t ^ 7 ≤ W.J :=
      le_trans (pow_le_pow_right₀ (by linarith) (by have := hB.w376248; omega)) hB.w845750
    obtain ⟨lower,mid,_,upper⟩ := covariance W
    have nonneg : 0 ≤ w927159 W.t W.Λ := (le_trans (by positivity) lower)
    have main : v066965 W.t * (n * w927159 W.t W.Λ) ≤
        (2/5) * n * ((w682037 W.b W.t : ℕ) : ℝ)^2 / W.t^2 := by
      have ηpos := hη.1
      refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mid.trans upper) hn) ηpos.le) (le_of_eq ?_)
      unfold v066965
      field_simp
    unfold Lift.w832852
    rw [cap_coe (by linarith)]
    have card : (W.Λ.card:ℝ) = 1 := by simp [Lift.Λ, band]
    rw [card]
    have rest := secondary (L := ((w682037 W.b W.t : ℕ) : ℝ))
      w579674 w400511 hn (by linarith) (Nat.cast_nonneg k) hk hs0 hs
    constructor
    · have := hη.1
      positivity
    refine le_trans (add_le_add main rest) (le_of_eq ?_)
    ring

theorem counted : Counted := by
  intro A d n W P hP
  have w513829 : (0 : ℝ) ≤ W.J := by linarith [W.scales.w310904]
  obtain ⟨h, h'⟩ := w758436 w513829 hP
  obtain ⟨𝒥, w117811, -⟩ := W.w647818.w515110
  have eq := (w117811 P h h').2
  have B := W.w453731 P h h'
  refine ⟨?_, B.exact, fun E a hE => ?_, fun E a β hE => ?_⟩
  · rw [eq]
    exact w345776 (𝒥 P h h') (cap W.b W.t) (w684300 W.w647818.w865349) fun x hx =>
      ⟨(W.w647818.mem x hx).1, (W.w647818.mem x hx).2.trans (cap_ge (by linarith [W.w647818.w865349]))⟩
  · refine (B.w305471 E a hE).trans (le_of_eq ?_)
    simp only [Lift.w721885]
    ring
  · rw [eq]
    exact (𝒥 P h h').unit E _ β hE

end ErdosWoods.Three.Levels
