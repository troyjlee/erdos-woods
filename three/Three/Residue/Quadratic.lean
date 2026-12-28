import Three.Residue.ShortGrid
import P.M75567

/-!
Adapted from Project 11, P.M54950 and P.M75567, under the Apache License 2.0.
The height loss in these statements is 100/t.
-/
noncomputable section
namespace w439130.E.w969710
open w357961 w357961.w080701

open private w023036 w584047 v498324 from P.M75567

def QuadraticLoss : Prop := ∀ {p n j : ℕ} {t η l ε : ℝ}, w111917 p n t η l → j < n → 0 ≤ ε → ε ≤ 5 * t⁻¹ ^ 4 →
  10 ≤ w771743 η l j ∧ lo η l * ε + 6 ≤ w771743 η l j / 5 ∧
    (w771743 η l j + lo η l * ε + 14) * shortLoss t η l (w771743 η l j) (lo η l * ε + 6) 9 ≤
      (1 + 100 / t) * lo η l ^ 2 * v489123 η

private theorem lossPowers {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) : u ^ 4 + 4 * u ^ 5 + 4 * u ^ 9 ≤ u^2 := by
  have u1 : u ≤ 1 := hu.trans (by norm_num)
  have h3 : u ^ 2 ≤ (1 / 1000) ^ 2 := pow_le_pow_left₀ hu0.le hu 2
  have w911673 : u ^ 3 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le u1 (by norm_num)
  have w754179 : u ^ 7 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le u1 (by norm_num)
  have sum : u ^ 2 + 4 * u ^ 3 + 4 * u ^ 7 ≤ 1 := by linarith
  have split : u ^ 4 + 4 * u ^ 5 + 4 * u ^ 9 = u^2 * (u ^ 2 + 4 * u ^ 3 + 4 * u ^ 7) := by ring
  rw [split]
  nlinarith [mul_le_mul_of_nonneg_left sum (sq_nonneg u)]

private theorem mainTerm {u M D X ν : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hM : 0 ≤ M) (hD0 : 0 ≤ D)
    (hD : D ≤ (1 + u ^ 4) * M) (w773892 : 0 < ν - 1) (ratio : X - (ν - 1) ≤ 4 * u ^ 5 * (ν - 1)) :
    X * (D / (ν - 1)) ≤ (1 + u^2) * M := by
  have h1 : X / (ν - 1) ≤ 1 + 4 * u ^ 5 := by rw [div_le_iff₀ w773892]; linarith
  have h4 := mul_le_mul_of_nonneg_left (lossPowers hu0 hu) hM
  calc X * (D / (ν - 1)) = D * (X / (ν - 1)) := by ring
    _ ≤ D * (1 + 4 * u ^ 5) := mul_le_mul_of_nonneg_left h1 hD0
    _ ≤ (1 + u ^ 4) * M * (1 + 4 * u ^ 5) := mul_le_mul_of_nonneg_right hD (by positivity)
    _ = M + M * (u ^ 4 + 4 * u ^ 5 + 4 * u ^ 9) := by ring
    _ ≤ (1 + u^2) * M := by linarith

private theorem linearTerm {u L M X e : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hL : 0 ≤ L) (hX : X ≤ 3 * L * u)
    (he0 : 0 ≤ e) (he : e ≤ 6 * L * u ^ 8) (hM : L ^ 2 * u ^ 4 / 2 ≤ M) : X * (4 * e) ≤ u^2 / 2 * M := by
  have w287050 : u ^ 3 ≤ (1 / 1000) ^ 3 := pow_le_pow_left₀ hu0.le hu 3
  have h2 := mul_le_mul_of_nonneg_left w287050 (by positivity : 0 ≤ L ^ 2 * u ^ 6)
  have h0 : 0 ≤ L ^ 2 * u ^ 6 := by positivity
  have h3 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ u^2 / 2)
  calc X * (4 * e) ≤ 3 * L * u * (4 * (6 * L * u ^ 8)) :=
        mul_le_mul hX (by linarith) (by positivity) (by positivity)
    _ = 72 * (L ^ 2 * u ^ 6 * u ^ 3) := by ring
    _ ≤ u^2 / 2 * (L ^ 2 * u ^ 4 / 2) := by linarith
    _ ≤ u^2 / 2 * M := h3

private theorem quadraticTerm {u L M X ν K e : ℝ} (hu0 : 0 < u) (_hu : u ≤ 1 / 1000) (w095620 : 0 < ν)
    (hX : X ≤ 11 / 10 * ν) (hK0 : 0 ≤ K) (hK : K * u ^ 10 ≤ 11 / 10) (he0 : 0 ≤ e) (he : e ≤ 6 * L * u ^ 8)
    (hM : L ^ 2 * u ^ 4 / 2 ≤ M) : X * (K * e ^ 2 / ν) ≤ 88*u^2 * M := by
  have h1 : X / ν ≤ 11 / 10 := by rw [div_le_iff₀ w095620]; exact hX
  have h2 : e ^ 2 ≤ (6 * L * u ^ 8) ^ 2 := pow_le_pow_left₀ he0 he 2
  have h3 : K * e ^ 2 ≤ 40 * L ^ 2 * u ^ 6 := by
    calc K * e ^ 2 ≤ K * (6 * L * u ^ 8) ^ 2 := mul_le_mul_of_nonneg_left h2 hK0
      _ = 36 * L ^ 2 * u ^ 6 * (K * u ^ 10) := by ring
      _ ≤ 36 * L ^ 2 * u ^ 6 * (11 / 10) := mul_le_mul_of_nonneg_left hK (by positivity)
      _ ≤ _ := by linarith only [show 0 ≤ L^2*u^6 by positivity]
  calc X * (K * e ^ 2 / ν) = X / ν * (K * e ^ 2) := by ring
    _ ≤ 11 / 10 * (40 * L ^ 2 * u ^ 6) := mul_le_mul h1 h3 (by positivity) (by norm_num)
    _ = 88*u^2 * (L ^ 2 * u ^ 4 / 2) := by ring
    _ ≤ 88*u^2 * M := mul_le_mul_of_nonneg_left hM (by positivity)

private theorem countTerm {u L M X K : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hL : 0 ≤ L)
    (hX : X ≤ 3 * L * u) (hK0 : 0 ≤ K) (hK : K * u ^ 10 ≤ 2) (w641148 : 864 ≤ L * u ^ 15)
    (hM : L ^ 2 * u ^ 4 / 2 ≤ M) : X * (9 * (K + 2)) ≤ u^2 / 4 * M := by
  have pos : 0 < u ^ 10 := by positivity
  refine le_of_mul_le_mul_right ?_ pos
  have w645937 : u ^ 10 ≤ 1 := pow_le_one₀ hu0.le (hu.trans (by norm_num))
  have h3 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ u^2 / 4 * u ^ 10)
  have h4 : 864 * (L * u) ≤ L * u ^ 15 * (L * u) := mul_le_mul_of_nonneg_right w641148 (by positivity)
  calc X * (9 * (K + 2)) * u ^ 10 = 9 * X * (K * u ^ 10 + 2 * u ^ 10) := by ring
    _ ≤ 9 * (3 * L * u) * 4 := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ ≤ u^2 / 4 * u ^ 10 * (L ^ 2 * u ^ 4 / 2) := by linarith
    _ ≤ u^2 / 4 * M * u ^ 10 := by linarith

private theorem sumTerms {u L w ν e K D : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hL : 1 ≤ 2 * L * u ^ 40)
    (hw : u ^ 4 / 2 ≤ w) (hD0 : 0 ≤ D) (hD : D ≤ (1 + u ^ 4) * (L ^ 2 * w)) (w563615 : L * u ^ 2 / 2 ≤ ν)
    (w678936 : ν ≤ 2 * L * u) (he0 : 0 ≤ e) (he : e ≤ 5 * L * u ^ 8 + 6) (hK0 : 0 ≤ K) (hK : K * u ^ 10 ≤ 11 / 10) :
    10 ≤ ν ∧ e ≤ ν / 5 ∧
      (ν + e + 14) * (D / (ν - 1) + 4 * e + K * e ^ 2 / ν + 9 * (K + 2)) ≤ (1 + 100 * u^2) * (L ^ 2 * w) := by
  have u1 : u ≤ 1 := hu.trans (by norm_num)
  have w641148 := w023036 hu0 hu hL
  have w763331 : 0 ≤ L := by
    by_contra h
    have : L * u ^ 30 < 0 := mul_neg_of_neg_of_pos (not_le.mp h) (by positivity)
    linarith
  have lower (k : ℕ) (hk : k ≤ 30) : 10 ^ 9 ≤ L * u ^ k :=
    w641148.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu0.le u1 hk) w763331)
  have shift (k m : ℕ) : L * u ^ (k + m) ≤ L * u ^ k * (1 / 1000) ^ m := by
    rw [pow_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu m) (by positivity)
  have p1 := lower 1 (by norm_num)
  have p2 := lower 2 (by norm_num)
  have w268965 := lower 7 (by norm_num)
  have w109661 := lower 8 (by norm_num)
  have w881982 := lower 15 (by norm_num)
  have s2 := shift 2 6
  have w092168 := shift 7 1
  have s1 := shift 1 7
  norm_num at s2 w092168 s1
  have w694113 : e ≤ 6 * L * u ^ 8 := by linarith
  have e1 : e + 14 ≤ ν / 10 := by linarith
  have hν : 10 ≤ ν := by linarith
  refine ⟨hν, by linarith, ?_⟩
  have M0 : L ^ 2 * u ^ 4 / 2 ≤ L ^ 2 * w := by
    have := mul_le_mul_of_nonneg_left hw (sq_nonneg L)
    linarith
  have w592558 : 0 ≤ L ^ 2 * w := le_trans (by positivity) M0
  have w338154 : 0 ≤ u^2 * (L ^ 2 * w) := mul_nonneg (sq_nonneg u) w592558
  have w441309 : ν + e + 14 ≤ 3 * L * u := by linarith
  have ratio : ν + e + 14 - (ν - 1) ≤ 4 * u ^ 5 * (ν - 1) := by
    have h1 := mul_le_mul_of_nonneg_left w563615 (by positivity : (0 : ℝ) ≤ 4 * u ^ 5)
    have w886201 : u ^ 5 ≤ 1 := pow_le_one₀ hu0.le u1
    have h2 : 4 * u ^ 5 * (L * u ^ 2 / 2) = 2 * (L * u ^ 7) := by ring
    linarith
  have termA := mainTerm hu0 hu w592558 hD0 hD (by linarith) ratio
  have termB := linearTerm hu0 hu w763331 w441309 he0 w694113 M0
  have termC := quadraticTerm (ν := ν) (X := ν + e + 14) hu0 hu (by linarith) (by linarith) hK0 hK he0 w694113 M0
  have termD := countTerm (X := ν + e + 14) hu0 hu w763331 w441309 hK0 (by linarith only [hK]) (by linarith) M0
  have split : (ν + e + 14) * (D / (ν - 1) + 4 * e + K * e ^ 2 / ν + 9 * (K + 2)) =
      (ν + e + 14) * (D / (ν - 1)) + (ν + e + 14) * (4 * e) + (ν + e + 14) * (K * e ^ 2 / ν) +
        (ν + e + 14) * (9 * (K + 2)) := by ring
  rw [split]
  linarith

theorem quadraticLoss : QuadraticLoss := by
  intro p n j t η l ε w654594 hj ε0 w873955
  have t0 : 0 < t := lt_of_lt_of_le (by norm_num) w654594.w641148
  obtain ⟨s, hs⟩ : ∃ s, s = √t := ⟨_, rfl⟩
  have s2 : s ^ 2 = t := by rw [hs]; exact Real.sq_sqrt t0.le
  have w252278 : 1000 ≤ s := by rw [hs, Real.le_sqrt (by norm_num) t0.le]; linarith [w654594.w641148]
  have s0 : 0 < s := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = s⁻¹ := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  have us : u * s = 1 := by rw [hu]; exact inv_mul_cancel₀ s0.ne'
  have w496604 : u ≤ 1 / 1000 := by nlinarith [mul_le_mul_of_nonneg_left w252278 u0.le]
  have hη : η = u ^ 4 := by rw [w654594.width, ← s2, hu]; ring
  have w512593 := w654594.par.w512593
  have w305028 := w654594.par.w173977
  have hl : 0 ≤ l := by linarith [w654594.par.w079641]
  have w763331 : 0 ≤ lo η l := by unfold lo; nlinarith
  have L2 : l / 2 ≤ lo η l := by unfold lo; nlinarith
  have w684822 : t ^ 20 * u ^ 40 = 1 := by rw [← s2, ← pow_mul, ← mul_pow, mul_comm, us]; norm_num
  have hL : 1 ≤ 2 * lo η l * u ^ 40 := by
    have := mul_le_mul_of_nonneg_right w654594.pow (by positivity : (0 : ℝ) ≤ u ^ 40)
    nlinarith [mul_le_mul_of_nonneg_right L2 (by positivity : (0 : ℝ) ≤ u ^ 40)]
  obtain ⟨hw1, w503105⟩ := w584047 w512593 w305028
  have hw : u ^ 4 / 2 ≤ v489123 η := by rw [← hη]; nlinarith
  have hD := v498324 w512593 w305028 hl
  have w033666 : 1 + η = 1 + u ^ 4 := by rw [hη]
  rw [w033666] at hD
  have hD0 : 0 ≤ w469999 η l := by
    have e : w469999 η l = lo η l * (l * (3 * η / 4)) := by unfold w469999 lo v579514; ring
    rw [e]
    positivity
  have w579066 : 0 ≤ v489123 η := le_trans (by positivity) hw
  have w426023 : (j : ℝ) + 1 ≤ t := by
    have : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj
    push_cast at this
    linarith [w654594.order]
  have w640062 : u ^ 2 / 2 ≤ √((2 * j + 1) * v489123 η) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have : v489123 η ≤ (2 * j + 1) * v489123 η := le_mul_of_one_le_left w579066 (by linarith)
    nlinarith
  have w086907 : √((2 * j + 1) * v489123 η) ≤ 2 * u := by
    rw [Real.sqrt_le_left (by positivity)]
    have h2 : (2 * j + 1) * v489123 η ≤ (2 * t) * η :=
      mul_le_mul (by linarith) w503105 (by linarith) (by positivity)
    have h3 : 2 * t * η = 2 * u ^ 2 := by
      have e : s ^ 2 * u ^ 4 = u ^ 2 * (u * s) ^ 2 := by ring
      rw [hη, ← s2, mul_assoc, e, us]
      ring
    nlinarith
  have w563615 : lo η l * u ^ 2 / 2 ≤ w771743 η l j := by
    unfold w771743; nlinarith [mul_le_mul_of_nonneg_left w640062 w763331]
  have w678936 : w771743 η l j ≤ 2 * lo η l * u := by
    unfold w771743; nlinarith [mul_le_mul_of_nonneg_left w086907 w763331]
  have hε : ε ≤ 5 * u ^ 8 := by rw [← s2] at w873955; rw [hu]; convert w873955 using 1; ring
  have he : lo η l * ε + 6 ≤ 5 * lo η l * u ^ 8 + 6 := by nlinarith [mul_le_mul_of_nonneg_left hε w763331]
  have hK : (shortCount t : ℝ) * u ^ 10 ≤ 11 / 10 := by
    have h1 : (shortCount t : ℝ) < t ^ 5 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : t ^ 5 * u ^ 10 = 1 := by rw [← s2, ← pow_mul, ← mul_pow, mul_comm, us]; norm_num
    have h3 : u ^ 10 ≤ 1/10 := (pow_le_of_le_one u0.le (w496604.trans (by norm_num)) (by decide : 10 ≠ 0)).trans (by linarith only [w496604])
    nlinarith [mul_le_mul_of_nonneg_right h1.le (by positivity : (0 : ℝ) ≤ u ^ 10)]
  have key := sumTerms u0 w496604 hL hw hD0 hD w563615 w678936 (by positivity) he (by positivity) hK
  refine ⟨key.1, key.2.1, ?_⟩
  have h3 : 100 / t = 100 * u^2 := by rw [← s2, hu]; ring
  have w450665 : 0 < w771743 η l j - 1 := by linarith [key.1]
  have w314287 : 0 ≤ w469999 η l / (w771743 η l j - 1) + 4 * (lo η l * ε + 6) +
      (shortCount t : ℝ) * (lo η l * ε + 6) ^ 2 / w771743 η l j + 9 * ((shortCount t : ℝ) + 2) := by
    have h1 := div_nonneg hD0 w450665.le
    have h2 : 0 ≤ (shortCount t : ℝ) * (lo η l * ε + 6) ^ 2 / w771743 η l j :=
      div_nonneg (by positivity) (by linarith [key.1])
    have h4 : 0 ≤ lo η l * ε := by positivity
    have h5 : 0 ≤ (shortCount t : ℝ) := by positivity
    linarith
  unfold shortLoss
  rw [h3, mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith) w314287) key.2.2

end w439130.E.w969710
