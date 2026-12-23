"""Specialize the Project 11 distance and height bounds for three terms.

The inputs are unchanged. The build script checks every source digest before
writing a separate tree, and Lean checks all proofs in the tree.

M14276, M20073 and M88351 change the local comparison tolerance and prove the
corresponding normal law estimate. The positive translation allows distance
error Λ/Q^43, while the negative translation retains Λ/Q^60. M44105 and M54083
check the translation and prime powers at this precision. M97351 changes the
row interface. M17789, M38777, M21430, M61457 and M79862 propagate its bounds
through the prime selection. The small-weight height error Λ² J/Q^9 is passed
through M97351 and M70656. M19756 sharpens the error multiplier to Q^10.
M72146, M86149, M11911 and M40186 use Q^(-30) for the local comparison and
Q^(-14) for the square root bound. No target theorem is supplied as an input.
"""
from hashlib import sha256

# Original SHA-256, then replacements of inclusive one-based line ranges.
# A range ending one before its start inserts lines at the start.
CHANGES = {
    "M11911": ("c91a6c76dd78874cfef32d664675c6b1831b1b36bbef9e6adcd5681d5bd32271", [
        (30, 30, r'''    (h : K.w919035) {q : Nat.Primes} {δ r : ℝ} (hδ : δ ≤ 1 / (K.Q : ℝ) ^ 28) (hr0 : 0 ≤ r)
'''),
        (32, 33, r'''    Real.log (q : ℕ) * (√δ * r) ≤ K.w717789 6 * K.J := by
  have hs : √δ ≤ 1 / (K.Q : ℝ) ^ 14 := by
'''),
        (37, 37, r'''  have hQ := (h.w108856 6).ne'
'''),
        (39, 39, r'''    _ ≤ 1 / (K.Q : ℝ) ^ 14 * ((K.Q : ℝ) ^ 8 * K.w014017 * K.J) :=
'''),
        (41, 42, r'''    _ = K.w717789 6 * K.J := by
        rw [K.w057680, show (K.Q : ℝ) ^ 14 = (K.Q : ℝ) ^ 8 * (K.Q :     ℝ) ^ 6 by ring]
'''),
        (48, 49, r'''    {U : w539527 A n (w536022 dep)} (hT : a.w122264 T U (1 / (K.Q : ℝ) ^ 30) 3)
    (hT' : a.w122264 T' U (1 / (K.Q : ℝ) ^ 30) 3) : w919496.v560712 T T' ≤ 1 / (K.Q : ℝ) ^ 28 := by
'''),
        (54, 57, r'''  have w264636 : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 30 :=
    one_div_le_one_div_of_le (h.w108856 30) (h.w360916 (by norm_num))
  have w687945 := h.w402796 zero_le_one (i := 28) (j := 30) (by norm_num)
  have hpos : 0 ≤ 1 / (K.Q : ℝ) ^ 30 := by positivity
'''),
        (74, 74, r'''  have w800729 : v288354.w836350 K.level a.frame (g⁻¹ • y) (1 / (K.Q : ℝ) ^ 14) (10 * K.π)
'''),
        (91, 91, r'''  have e₂ : (K.Q : ℝ) ^ 10 * K.w014017 * K.J * (1 / (K.Q : ℝ) ^ 14) = K.w717789 4 * K.J := by
'''),
        (93, 93, r'''    rw [K.w057680, show (K.Q : ℝ) ^ 14 = (K.Q : ℝ) ^ 10 * (K.Q : ℝ) ^ 4 by ring]
'''),
        (127, 128, r'''  have hsum : K.w717789 4 + K.w717789 6 + K.w717789 10 ≤ K.w717789 2 := by
    linarith [h.w216088 (i := 4) (j := 6) (by norm_num),
'''),
        (132, 132, r'''  have h7 := mul_pos (h.w978070 6) w513829
'''),
    ]),
    "M14276": ("4f2624ea2c113ecdd789a4d38fd5b677b8411a71642199508e64a8834f3de886", [
        (73, 73, r'''  w598881 : 0 ≤ K.level.w199728 ∧ K.level.w199728 * (K.Q : ℝ) * 32 ≤ K.w717789 45
'''),
        (99, 99, r'''    (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (r : ℕ := 60) : Prop where
'''),
        (106, 106, r'''  rep : K.w876224 Z a y (K.w717789 r) 100 1
'''),
        (112, 112, r'''    (a : σ × Fin n → ℝ≥0) (y : A.M.F), K.w325583 Z z α γ a y 43 → ∃ h : ℕ → A.M.F,
'''),
        (114, 114, r'''      K.w876224 (w626543 Z α γ 1 u) ((K.k : ℝ≥0) • a) (h u) (K.k * (2 * K.w717789 43)) 98 2)
'''),
    ]),
    "M17789": ("03370a2bf4ff46f5ce1f1ce3cdcc10dc659cc45ef456e36f09d4570b12d84cb5", [
        (29, 28, r'''  have soften {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → w226370}
      {a : σ × Fin n → ℝ≥0} {y : A.M.F} (h : K.w876224 Z a y (K.w717789 60) 100 1) :
      K.w876224 Z a y (K.w717789 43) 100 1 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, mono, -⟩ := w982958.w485728
    exact ⟨h.1, mono _ _ _ _ _ _ _ _ _ _ h.2 (hN.w216088 (by decide)) le_rfl le_rfl⟩
'''),
        (73, 77, r'''    w370594 := soften hy₀
    w595336 := (soften hy₀).v290810 hN Sum.inl_injective (fun _ _ => rfl) hw
    w377796 := ⟨w181829, soften hyp⟩
    w000284 := fun ω => soften (hΘ ω).2.1
    w801304 := fun ω => (soften (hΘ ω).2.1).v290810 hN (w779453 hs)
'''),
        (83, 83, r'''      (w717301 K dep τ) R.yp 43 := by
'''),
        (119, 119, r'''        (K.π / (K.Q : ℝ) ^ 20) (m * K.w717789 42))
'''),
    ]),
    "M19756": ("772890a855cb61b1cb1eccffc0291aed25c6c70d79bf673b941b701a5988400c", [
        (48, 50, r'''  have hk₃ : 2 * (19 * (Nat.log 2 K.Q + 1)) ≤ 10 * K.Q := by
    have b : ∀ j : ℕ, 5 ≤ j → 4 * (j+1) ≤ 2 ^ j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => decide
      | succ n hn ih => rw [pow_succ]; omega
    have hQ2 := h.w118401
    by_cases h5 : 5 ≤ Nat.log 2 K.Q
    · have := (b _ h5).trans (Nat.pow_log_le_self 2 (by omega : K.Q ≠ 0))
      omega
    · omega
'''),
        (54, 54, r'''  have w792315 : ((2 * k : ℕ) : ℝ) ≤ 10 * K.Q := by exact_mod_cast hk₃
'''),
        (83, 83, r'''    have e₃ : 2 * ((2 * k : ℕ) : ℝ) * K.level.w068945 ≤ 2 * (10 * K.Q) * K.μ := by
'''),
        (90, 90, r'''  have ha' : 0 ≤ K.w717789 55 * K.J := mul_nonneg (h.w978070 55).le h.w705503.le
'''),
        (129, 129, r'''  have c₁ : ((K.Q : ℝ) ^ 8 * K.w014017 * K.J / 2 ^ k + 2 * (K.w717789 55 * K.J) +
'''),
        (132, 132, r'''    linarith [hE (i := 11) (j := 55) (by norm_num), w745764 (i := 10) (j := 11) (by norm_num),
'''),
        (135, 135, r'''      2 * (K.w717789 55 * K.J)) ≤ (K.Q : ℝ) ^ 10 * K.w014017 * K.J := by
'''),
        (137, 138, r'''    have b₁ : K.w717789 55 * K.J ≤ (K.Q : ℝ) ^ 8 * K.w014017 * K.J := by
      have := hE (Nat.zero_le 55)
'''),
        (142, 143, r'''    have b₃ : 2 * (K.w717789 55 * K.J) ≤ (K.Q : ℝ) ^ 8 * K.w014017 * K.J := by
      have x := h.w057182 (show 54 < 55 by decide)
      have y := (hE (show 0 ≤ 54 by decide))
      rw [K.w346492] at y
      have z := le_mul_of_one_le_left hP.le (h.w429866 8)
      rw [← mul_assoc] at z
      linarith only [z,y,mul_le_mul_of_nonneg_right x h.w705503.le,
        mul_nonneg (h.w978070 55).le h.w705503.le]
    calc _ ≤ (40 * K.Q) * (2 * ((K.Q : ℝ) ^ 8 * K.w014017 * K.J)) :=
'''),
        (145, 146, r'''      _ = 80 * (K.Q : ℝ) ^ 9 * (K.w014017 * K.J) := by ring
      _ ≤ (K.Q : ℝ) ^ 10 * (K.w014017 * K.J) := by
'''),
        (149, 149, r'''      _ = (K.Q : ℝ) ^ 10 * K.w014017 * K.J := by ring
'''),
        (151, 151, r'''      2 * (K.w717789 55 * K.J)) * K.level.w675907 ≤ K.w717789 50 * K.J :=
'''),
        (153, 153, r'''          2 * (K.w717789 55 * K.J)) * (1 / (K.Q : ℝ) ^ 60) :=
'''),
        (155, 155, r'''      _ ≤ (K.Q : ℝ) ^ 10 * K.w014017 * K.J * (1 / (K.Q : ℝ) ^ 60) :=
'''),
        (157, 157, r'''      _ = K.w717789 50 * K.J := by
'''),
        (161, 161, r'''  have c₃ : K.w717789 50 * K.J + K.J / (K.Q : ℝ) ^ 60 ≤ K.w717789 40 * K.J := by
'''),
        (166, 166, r'''    linarith [hE (i := 41) (j := 50) (by norm_num), hE (i := 41) (j := 60) (by norm_num),
'''),
    ]),
    "M20073": ("e522f5a1ddb9b7d02dcf34b8e864838744b215b9a82b16792f21885347ccc1f9", [
        (136, 136, r'''    change 0 ≤ S.w199728 ∧ S.w199728 * (Q : ℝ) * 32 ≤ (S.lam : ℝ) / (Q : ℝ) ^ 45
'''),
        (142, 144, r'''    have w895711 : 64 * (Q : ℝ) ^ 47 ≤ t ^ 2 := by
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) ht _)
      rw [← pow_mul]
      exact (mul_le_mul_of_nonneg_right (by linarith : (64:ℝ) ≤ Q) (by positivity)).trans
        (by rw [← pow_succ']; exact pow_le_pow_right₀ w094685 (by decide))
    calc S.w199728 * (Q : ℝ) * 32 ≤ (2 * Q * S.lam / t ^ 2) * (Q : ℝ) * 32 := by
'''),
        (146, 148, r'''      _ ≤ (S.lam : ℝ) / (Q : ℝ) ^ 45 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        calc 2 * (Q : ℝ) * S.lam * Q * 32 * (Q : ℝ) ^ 45 = S.lam * (64 * (Q : ℝ) ^ 47) := by
'''),
    ]),
    "M21430": ("d911ad200420b1cbd8446e9dd74c5541e938e1e5fcec08bf92eaefd0842f7318", [
        (18, 18, r'''    ℓ * (N * K.w717789 50 * X₀ + K.w717789 43 * (w974918 + 2 * (N * K.w717789 50)) + 1) ≤
'''),
        (26, 27, r'''  have w776187 : (K.Q : ℝ) ^ 14 * K.w717789 56 = K.w717789 42 := h.w257874 rfl
  have eL : K.w861225 * K.w717789 43 = K.w717789 56 * K.J := K.w760867 43
'''),
        (29, 29, r'''  have w264636 := (h.w978070 43).le
'''),
        (37, 37, r'''  have b₂ : ℓ * (K.w717789 43 * (w974918 + 2 * (N * K.w717789 50))) ≤ K.w717789 42 * P := by
'''),
        (39, 40, r'''    have w376242 : (K.Q : ℝ) + 2 ≤ (K.Q : ℝ) ^ 14 := by
      have := h.w473987 (i := 1) (j := 14) (by norm_num)
'''),
        (42, 43, r'''    calc ℓ * (K.w717789 43 * (w974918 + 2 * (N * K.w717789 50)))
        ≤ K.w861225 * (K.w717789 43 * (N * (K.Q * K.w014017) + 2 * (N * K.w014017))) :=
'''),
        (47, 47, r'''      _ = K.w717789 56 * ((K.Q : ℝ) + 2) * P := by
'''),
        (49, 50, r'''      _ ≤ K.w717789 56 * (K.Q : ℝ) ^ 14 * P :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w376242 (h.w978070 56).le) hP0
'''),
        (152, 152, r'''  have w040182 : dist (w327204 • R.v922057 q m) (R.v922057 q m) ≤ m * (3 * K.w717789 43) :=
'''),
        (171, 172, r'''    have w776187 := K.w760867 43
    have w153027 : K.w717789 56 ≤ K.w717789 11 := h.w216088 (by norm_num)
'''),
        (174, 174, r'''    have hB : 0 ≤ 4 * ((K.Q : ℝ) ^ 2 * K.w014017) + 3 * K.w717789 43 :=
'''),
        (176, 176, r'''        (mul_nonneg (by norm_num) (h.w978070 43).le)
'''),
        (179, 179, r'''            m * (3 * K.w717789 43)) :=
'''),
        (181, 181, r'''      _ = (m * Real.log (q : ℕ)) * (4 * ((K.Q : ℝ) ^ 2 * K.w014017) + 3 * K.w717789 43) := by
'''),
        (183, 183, r'''      _ ≤ K.w861225 * (4 * ((K.Q : ℝ) ^ 2 * K.w014017) + 3 * K.w717789 43) :=
'''),
        (185, 185, r'''      _ = (4 * K.w717789 11 + 3 * K.w717789 56) * K.J := by
'''),
    ]),
    "M38777": ("f7cdf08adfa509be1ec72f26a31aaa5ba96d4519cfa1cfacdaa5b592466ec86c", [
        (52, 52, r'''      m * (7 / 10 * (K.Q : ℝ) ^ 2 * K.w014017 + (K.w717789 43 + K.w717789 43 + 1)) := by
'''),
        (61, 62, r'''  have e1 : (K.Q : ℝ) ^ 15 * (m * K.w717789 42) = m * K.w717789 27 := by
    rw [mul_left_comm, h.w257874 (a := 15) (i := 27) rfl]
'''),
        (64, 65, r'''  have w360717 := h.w216088 (i := 0) (j := 27) (by norm_num)
  have w264636 := h.w216088 (i := 0) (j := 43) (by norm_num)
'''),
        (67, 68, r'''  have hunit : K.w717789 27 +
      2 * (7 / 10 * (K.Q : ℝ) ^ 2 * K.w014017 + (K.w717789 43 + K.w717789 43 + 1)) ≤
'''),
        (72, 72, r'''    (mul_nonneg hm (h.w978070 42).le) hg.step).w340776 (R.v922057 q m)).mono hp ?_
'''),
        (79, 79, r'''    dist (g • R.v922057 q m) (R.v922057 q m) ≤ m * (3 * K.w717789 43) := by
'''),
        (87, 88, r'''  have : dist (g • R.y₀) R.y₀ ≤ 3 * K.w717789 43 := by
    linarith [(abs_le.1 hy.1).2, hy.2.2.2.2, h.w823120 (i := 43) (by decide)]
'''),
        (102, 103, r'''  have w153027 : K.w717789 56 * K.J ≤ (K.Q : ℝ) ^ 8 * K.w014017 / 2 * K.J := by
    have h1 := h.w216088 (i := 0) (j := 56) (by norm_num)
'''),
        (110, 110, r'''    _ ≤ K.w861225 * (w982958.w530450 K.level (w507064 K dep τ) 0 + K.w717789                                43) :=
'''),
        (115, 115, r'''    _ = K.w861225 * w982958.w530450 K.level (w507064 K dep τ) 0 + K.w717789                                 56 *
'''),
        (123, 123, r'''      ((K.Q : ℝ) ^ 8 * K.w014017 * K.J) (K.w717789 55 * K.J) (K.J / (K.Q : ℝ) ^ 60) := by
'''),
        (151, 151, r'''        ≤ K.w717789 55 * K.J * w225675 y.w219048 := by
'''),
        (154, 160, r'''          ≤ Real.log ((q : ℕ) : ℝ) * (w225675 y.w219048 * (m * (3 * K.w717789 43))) := by gcongr
        _ = (m * Real.log ((q : ℕ) : ℝ)) * (3 * K.w717789 43) * w225675 y.w219048 := by ring
        _ ≤ K.w861225 * (3 * K.w717789 43) * w225675 y.w219048 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (hg.hi.trans (sub_le_self _ h.w169921.1))
            (mul_nonneg (by norm_num) (h.w978070 43).le)) hn
        _ = (3 * K.w717789 56) * K.J * w225675 y.w219048 := by
          rw [mul_left_comm K.w861225, K.w760867]; ring
        _ ≤ K.w717789 55 * K.J * w225675 y.w219048 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by linarith [h.w057182 (show 55 < 56 by decide),h.w978070 56]) h.w705503.le) hn
    change -w620020.w680012 d q (R.v922057 q m) y - K.w717789 55 * K.J * w225675 y.w219048 ≤
'''),
    ]),
    "M40186": ("fe6797ef362af265633a7fe14112be7d1412efbe066f54850b79bd0dfccfccd1", [
        (238, 238, r'''  have w223115 := hN.w402796 zero_le_one (i := 4) (j := 30) (by norm_num)
'''),
    ]),
    "M44105": ("67fd6c08cd4b778aedff0a3989d4a06f33cf2c9e7536469a5a2fc81f380cfb6a", [
        (123, 123, r'''  have w032394_small : K.w717789 60 + 1 + K.w014017 * √(n / K.k) ≤ 2 * K.w717789 60 := by
'''),
        (135, 134, r'''  have w032394 : K.w717789 43 + 1 + K.w014017 * √(n / K.k) ≤ 2 * K.w717789 43 := by
    linarith [hN.w216088 (show 43 ≤ 60 by decide)]
'''),
    ]),
    "M54083": ("de1a69cc617fd268f32f55ceb26801b2430e5f40f6e95857421f83182417674e", [
        (71, 71, r'''    (hc : K.w325583 Z z α γ a y 43) :
'''),
        (75, 75, r'''        (K.π / (K.Q : ℝ) ^ 20) (m * K.w717789 42) := by
'''),
        (79, 79, r'''  have w424931 := (w424931 q hqW w713750 m).trans (mul_le_mul_of_nonneg_left (hb.w216088 (show 43 ≤ 60 by decide)) m.cast_nonneg)
'''),
        (111, 111, r'''  have he1 : 1 ≤ K.w717789 43 := hb.w823120 (by decide)
'''),
        (120, 120, r'''  have w160042 : dist y ((K.k : ℝ≥0)⁻¹ • f 0) ≤ 4 * K.w717789 43 :=
'''),
        (123, 123, r'''      (K.k * K.w717789 43) 99 1 :=
'''),
        (128, 128, r'''  have A1 : dist (g • y) ((K.k : ℝ≥0)⁻¹ • f u) ≤ 4 * K.w717789 43 :=
'''),
        (138, 138, r'''  have w620640 := mul_le_mul_of_nonneg_left (hb.w057182 (show 42 < 43 by norm_num))
'''),
        (140, 141, r'''  have w049095 : 0 ≤ (m : ℝ) * K.w717789 43 :=
    mul_nonneg (Nat.cast_nonneg m) (hb.w978070 43).le
'''),
        (145, 146, r'''    _ ≤ m * (4 * K.w717789 43) + m * K.w717789 43 + m * (4 * K.w717789 43) := by gcongr
    _ ≤ m * K.w717789 42 := by linarith
'''),
    ]),
    "M61457": ("40c90af74b51dec83fdd0461299bf2374fd9b8886d0b471d349d84d840eb69eb", [
        (40, 40, r'''  have w474264 := h.w823120 (i := 43) (by norm_num)
'''),
        (51, 51, r'''    have hdist : dist (g • (R.y₀ ⊞₂ R.Θ ω)) (R.y₀ ⊞₂ R.Θ ω) ≤ 7 * K.w717789 43 := by
'''),
        (55, 55, r'''    have w040236 : dist (g • R.w368079 q m ω) (R.w368079 q m ω) ≤ m * (7 * K.w717789 43) := by
'''),
        (63, 63, r'''    have w776187 := h.w057182 (i := 10) (j := 56) (by norm_num)
'''),
        (65, 65, r'''        ≤ (m * Real.log (q : ℕ)) * (7 * K.w717789 43) := by
'''),
        (67, 69, r'''      _ ≤ K.w861225 * (7 * K.w717789 43) := by gcongr
      _ = 7 * (K.w717789 56 * K.J) := by rw [mul_left_comm, K.w760867]
      _ ≤ K.w717789 10 * K.J := by nlinarith [h.w705503, h.w978070 56]
'''),
    ]),
    "M70656": ("082c691c6363f4df05b5ddd3442f76be21296c5147aa4dd74ca40a4a957d9fad", [
        (39, 39, r'''  have w778871 := h.w257874 (a := 10) (i := 40) (j := 50) rfl
'''),
        (43, 43, r'''  have w773800 := h.w057182 (show 9 < 40 by norm_num)
'''),
        (57, 58, r'''  have a2 : (K.Q : ℝ) ^ 10 * K.w014017 * K.J * (N * K.w717789 50) =
      K.w717789 40 * (N * K.J * K.w014017) := by
'''),
        (94, 94, r'''  have w861758 := h.w257874 (a := 10) (i := 50) (j := 60) rfl
'''),
        (103, 104, r'''  have t2 : (K.Q : ℝ) ^ 10 * K.w014017 * K.J * K.w717789 60 =
      K.w717789 50 * (K.w014017 * K.J) := by
'''),
        (108, 108, r'''  have w748634 := mul_le_mul_of_nonneg_right (h.w057182 (show 9 < 50 by norm_num)) hP
'''),
        (133, 133, r'''      d.D y ≤ K.w557612 a.w683768 (G.wt dep s t) + K.w717789 9 * K.w014017 * K.J ∧
'''),
        (170, 170, r'''  refine ⟨y, hy.1.1, fun _ => ⟨w181829, hy, hD.trans (add_le_add le_rfl w773342), ?_, ?_⟩⟩
'''),
    ]),
    "M72146": ("a0e0c2579d680f68dae854df6c4b133f0ada274934ecf44ff18447699c0b9708", [
        (185, 185, r'''        ^ 30) 3 :=
'''),
        (193, 193, r'''        ^ 30) 3 ∧
'''),
        (195, 195, r'''        (1 / (K.Q : ℝ) ^ 30) 3) := by
'''),
        (203, 203, r'''    a.w122264 (V.w130487 x) (V.w652067 x) (1 / (K.Q : ℝ) ^ 30) 3 ∧
'''),
        (220, 220, r'''  have h32 : 1 / (K.Q : ℝ) ^ 30 ≤ 1 / (K.Q : ℝ) ^ 4 :=
'''),
    ]),
    "M79862": ("457f88100d90730d15620df82badd43d09db3f2342786df27b792fa54bd920c5", [
        (65, 65, r'''    linarith [(abs_le.1 w420811).2, w485201 43, w485201 37, hQl two_pos]
'''),
    ]),
    "M86149": ("51e94d254025b50c667baad6a8756c67ef3a1ecf613019f0e4a6d71482756359", [
        (30, 30, r'''    w * (1 / q ^ 30 + 1 / q ^ 60) ≤ (1 / q ^ 14) ^ 2 := by
'''),
        (32, 32, r'''  have h₁ : 1 / q ^ 60 ≤ 1 / q ^ 30 :=
'''),
        (34, 37, r'''  have h₂ : q * (2 / q ^ 30) = 2 / q ^ 29 := by field_simp
  have h₃ : (1 / q ^ 14) ^ 2 = q / q ^ 29 := by field_simp
  calc w * (1 / q ^ 30 + 1 / q ^ 60) ≤ q * (2 / q ^ 30) :=
        mul_le_mul hw (by linarith [show 2 / q ^ 30 = 1 / q ^ 30 + 1 / q ^ 30 by ring])
'''),
        (39, 39, r'''    _ ≤ (1 / q ^ 14) ^ 2 := by
'''),
        (71, 71, r'''        (K.Q : ℝ) ^ 10 * K.w014017 * (K.w717789 60 + k / (K.Q : ℝ) ^ 14 + K.level.w675907)
'''),
        (78, 82, r'''  have e₁ : (K.Q : ℝ) ^ 10 * K.w717789 60 = K.w717789 50 := h.w257874 rfl
  have e₂ : (K.Q : ℝ) ^ 10 * K.w717789 18 = K.w717789 8 := h.w257874 rfl
  have e₃ : k / (K.Q : ℝ) ^ 14 ≤ 2 * K.w717789 18 := by
    rw [div_le_iff₀ (h.w108856 14)]
    have : (K.Q : ℝ) ^ 14 * K.w717789 18 = K.w717789 4 := h.w257874 rfl
'''),
        (87, 89, r'''  have f₁ := mul_le_mul_of_nonneg_left e₃ (by positivity : (0 : ℝ) ≤ (K.Q : ℝ) ^ 10 * K.w014017)
  have f₂ := mul_le_mul_of_nonneg_left e₄ (h.w108856 10).le
  have f₃ : (K.Q : ℝ) ^ 10 * K.w014017 * (2 * K.w717789 18) =
'''),
        (92, 92, r'''  have f₄ : (K.Q : ℝ) ^ 10 * K.w014017 * (K.w717789 60 + k / (K.Q : ℝ) ^ 14 +
'''),
        (94, 96, r'''      K.w014017 * ((K.Q : ℝ) ^ 10 * K.w717789 60) +
        (K.Q : ℝ) ^ 10 * K.w014017 * (k / (K.Q : ℝ) ^ 14) +
        (K.Q : ℝ) ^ 10 * (K.w014017 * K.level.w675907) := by ring
'''),
        (109, 109, r'''  have w319233 := mul_le_mul_of_nonneg_left (h.w057182 (by norm_num : 7 < 50)) w378092.le
'''),
        (111, 111, r'''  have w114470 := h.w057182 (show 7 < 50 by norm_num)
'''),
        (126, 126, r'''        (N / (K.Q : ℝ) ^ 14) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ) := by
'''),
        (173, 173, r'''  have w661166 := w546358 K.level a.frame _ _ _ _ (k / (K.Q : ℝ) ^ 14) (10 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
'''),
    ]),
    "M88351": ("f31adf03efb84246e537ef8478bf5c70f7f5c1898956cb73906bf3d1946afd26", [
        (30, 39, r''''''),
        (71, 71, r'''    a.w122264 (y.step l) (a.w696550 z s t b) (1 / (K.Q : ℝ) ^ 30 + 2 * δ / K.w014017)
'''),
        (156, 157, r'''  have hr : 0 < K.w717789 30 / 6 := div_pos (h.w978070 _) (by norm_num)
  have hR := w751008 A P y' w v e (K.w717789 30 / 6) ((l : ℝ) / N) w598398 hr hnorm w469865
'''),
        (166, 166, r'''  have he : 15 * e ≤ K.w717789 45 := by
'''),
        (168, 170, r'''    have w264636 := h.w057182 (show 45 < 50 by decide)
    have w125 := h.w057182 (show 50 < 52 by decide)
'''),
        (173, 179, r'''    linarith only [this,w264636,w125,h.w598881.2,(h.w978070 45).le]
  have w502249 : e / (K.w717789 30 / 6) ≤ (2 / 5) / (K.Q : ℝ) ^ 15 := by
    rw [div_le_div_iff₀ hr (h.w108856 15)]
    have := h.w257874 (a := 15) (i := 30) (j := 45) rfl
    linarith only [this,(h.w978070 30).le,mul_le_mul_of_nonneg_right he (h.w108856 15).le]
  have w886000 : 2 * (e / (K.w717789 30 / 6)) ^ 2 ≤ (1/3) / (K.Q : ℝ) ^ 30 := by
    have he0 : 0 ≤ e / (K.w717789 30 / 6) := div_nonneg (dist_nonneg.trans w469865) hr.le
'''),
        (181, 187, r'''    refine (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [div_pow, ← pow_mul, show 15*2 = (30:ℕ) by decide, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have w062432 : 2 * (K.w717789 30 / 6) / Real.sqrt (2 * Real.pi * v) ≤ (2/3) / (K.Q : ℝ) ^ 30 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) w227713) (h.w108856 30)]
    have := h.w257874 (a := 30) (i := 0) (j := 30) rfl
'''),
        (189, 190, r'''    linarith only [this,w227713]
'''),
        (194, 194, r'''    _ ≤ 1 / (K.Q : ℝ) ^ 30 + 2 * δ / K.w014017 := by
      refine add_le_add (hR.trans ?_) hshift
      refine (add_le_add w886000 w062432).trans ?_
      rw [← add_div]
      exact le_of_eq (by ring)
'''),
    ]),
    "M97351": ("663b1baca266f6569d33359f2f447a2690cb1384501271d891bb94c0ea1e3e00", [
        (94, 98, r'''  w370594 : K.w876224 (Z ∘ Sum.inl) (w575901 K dep τ) y₀ (K.w717789 43) 100 1
  w595336 : K.w876224 Z (w507064 K dep τ) y₀ (K.w717789 43) 100 1
  w377796 : K.w077889 yp ∧ K.w876224 Z (w717301 K dep τ) yp (K.w717789 43) 100 1
  w000284 : ∀ ω, K.w876224 (Z ∘ w766202 K dep τ) (w520435 K dep τ ω) (Θ ω) (K.w717789 43) 100 1
  w801304 : ∀ ω, K.w876224 Z (w745136 K dep τ ω) (Θ ω) (K.w717789 43) 100 1
'''),
        (120, 120, r'''      (K.π / (K.Q : ℝ) ^ 20) (m * K.w717789 42)
'''),
        (147, 147, r'''    -w620020.w680012 d q Λ y ≤ K.w717789 10 * K.J * w225675 y.w219048 + (K.Q : ℝ) ^ 10 *
'''),
        (236, 236, r'''      K.w557612 a.w683768 (G.wt dep s t) + K.w717789 9 * K.w014017 * K.J ∧
'''),
    ]),

}


def adapt(stem: str, source: bytes) -> bytes:
    if stem not in CHANGES:
        return source
    expected, replacements = CHANGES[stem]
    if sha256(source).hexdigest() != expected:
        raise ValueError(f"Unexpected Project 11 version in {stem}")
    lines = source.decode("utf-8").splitlines(keepends=True)
    for first, last, new in reversed(replacements):
        lines[first - 1:last] = [new]
    return "".join(lines).encode("utf-8")
