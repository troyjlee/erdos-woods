"""Specialize the Project 11 distance and height bounds for three terms.

The inputs are unchanged. The build script checks every source digest before
writing a separate tree, and Lean checks all proofs in the tree.

M14276, M20073 and M88351 use local error Q^(-24). The displacement is at
most Λ/(16 Q^36). M44105, M54083 and M04019 check the translations, with
distance Λ/Q^28 on large rows and Λ/Q^54 on small rows. M97351 records
these bounds, n ≤ 2, the label count and a logarithmic factor. M92248,
M98938, M39455 and M24522 pass the label count through the construction.
M17789, M38777, M21430, M61457 and M79862 propagate the distance errors.
M60317 and M38777 bound the norm with the logarithmic factor saved.
M19756 uses it to reduce the error multiplier to Q^7 when Q ≥ 2^40.
M72146, M86149, M11911 and M40186 propagate the local comparison and its
square-root estimate. M70656, M98575 and M99090 use the small rows.
No target theorem is supplied as an input.
"""
from hashlib import sha256

# Original SHA-256, then replacements of inclusive one-based line ranges.
# A range ending one before its start inserts lines at the start.
CHANGES = {
    "M04019": ("f318c845ba09df7ac2c2c26eccd22100db842ef339a4b5990522b76a07f52b62", [
        (169, 170, r'''        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have a1 : K.w717789 60 + 1 + (S.lam : ℝ) * √((n : ℝ) / K.k) ≤ 2 * K.w717789 60 :=
          w444176.w560985 hN w262862 w942730
        have a2 : K.w717789 60 ≤ K.w717789 54 := hN.w216088 (by decide)
        linarith only [a1,a2]
'''),
    ]),
    "M11911": ("c91a6c76dd78874cfef32d664675c6b1831b1b36bbef9e6adcd5681d5bd32271", [
        (30, 33, r'''    (h : K.w919035) {q : Nat.Primes} {δ r : ℝ} (hδ : δ ≤ 9 / (K.Q : ℝ) ^ 24) (hr0 : 0 ≤ r)
    (hr : Real.log (q : ℕ) * r ≤ (K.Q : ℝ) ^ 7 * K.w014017 * K.J / logFactor K.Q) :
    Real.log (q : ℕ) * (√δ * r) ≤ K.w717789 5 * K.J := by
  have hs : √δ ≤ 3 / (K.Q : ℝ) ^ 12 := by
'''),
        (35, 35, r'''    rwa [div_pow, show (3:ℝ)^2 = 9 by norm_num, ← pow_mul]
'''),
        (37, 37, r'''  have hQ := (h.w108856 5).ne'
'''),
        (39, 42, r'''    _ ≤ 3 / (K.Q : ℝ) ^ 12 * ((K.Q : ℝ) ^ 7 * K.w014017 * K.J / 3) :=
        mul_le_mul hs (hr.trans (div_le_div_of_nonneg_left
          (by have := h.w355061; have := h.w705503; positivity) (by norm_num)
          (by exact_mod_cast (show 3 ≤ logFactor K.Q by unfold logFactor;omega))))
          (mul_nonneg w463900 hr0) (by positivity)
    _ = K.w717789 5 * K.J := by
        rw [K.w057680, show (K.Q : ℝ) ^ 12 = (K.Q : ℝ) ^ 7 * (K.Q :     ℝ) ^ 5 by ring]
'''),
        (48, 49, r'''    {U : w539527 A n (w536022 dep)} (hT : a.w122264 T U (1 / (K.Q : ℝ) ^ 24) 3)
    (hT' : a.w122264 T' U (1 / (K.Q : ℝ) ^ 24) 3) : w919496.v560712 T T' ≤ 9 / (K.Q : ℝ) ^ 24 := by
'''),
        (54, 58, r'''  have w264636 : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 24 :=
    one_div_le_one_div_of_le (h.w108856 24) (h.w360916 (by norm_num))
  have hpos : 0 ≤ 1 / (K.Q : ℝ) ^ 24 := by positivity
  rw [show (9:ℝ) / (K.Q:ℝ)^24 = 9 * (1 / (K.Q:ℝ)^24) by ring]
  linarith only [hpos,w264636,hT.w624164 h hs hT' hc]
'''),
        (74, 74, r'''  have w800729 : v288354.w836350 K.level a.frame (g⁻¹ • y) (1 / (K.Q : ℝ) ^ 11) (10 * K.π)
'''),
        (91, 91, r'''  have e₂ : (K.Q : ℝ) ^ 7 * K.w014017 * K.J * (1 / (K.Q : ℝ) ^ 11) = K.w717789 4 * K.J := by
'''),
        (93, 93, r'''    rw [K.w057680, show (K.Q : ℝ) ^ 11 = (K.Q : ℝ) ^ 7 * (K.Q : ℝ) ^ 4 by ring]
'''),
        (127, 128, r'''  have hsum : K.w717789 4 + K.w717789 5 + K.w717789 10 ≤ K.w717789 2 := by
    linarith [h.w216088 (i := 4) (j := 5) (by norm_num),
'''),
        (132, 132, r'''  have h7 := mul_pos (h.w978070 5) w513829
'''),
    ]),
    "M14276": ("4f2624ea2c113ecdd789a4d38fd5b677b8411a71642199508e64a8834f3de886", [
        (67, 66, r'''  largeQ : 1099511627776 ≤ K.Q
  short : n ≤ 2
'''),
        (73, 73, r'''  w598881 : 0 ≤ K.level.w199728 ∧ K.level.w199728 * 704 ≤ K.w717789 36
'''),
        (99, 99, r'''    (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (r : ℕ := 54) : Prop where
'''),
        (106, 106, r'''  rep : K.w876224 Z a y (K.w717789 r) 100 1
'''),
        (112, 112, r'''    (a : σ × Fin n → ℝ≥0) (y : A.M.F), K.w325583 Z z α γ a y 28 → ∃ h : ℕ → A.M.F,
'''),
        (114, 114, r'''      K.w876224 (w626543 Z α γ 1 u) ((K.k : ℝ≥0) • a) (h u) (K.k * (2 * K.w717789 28)) 98 2)
'''),
        (124, 124, r'''        (K.k * (2 * K.w717789 54)) 98 2) ∧
'''),
        (165, 164, r'''  largeQ : 1099511627776 ≤ Q
  short : n ≤ 2
'''),
    ]),
    "M17789": ("03370a2bf4ff46f5ce1f1ce3cdcc10dc659cc45ef456e36f09d4570b12d84cb5", [
        (29, 28, r'''  have soften {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → w226370}
      {a : σ × Fin n → ℝ≥0} {y : A.M.F} (h : K.w876224 Z a y (K.w717789 60) 100 1) :
      K.w876224 Z a y (K.w717789 28) 100 1 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, mono, -⟩ := w982958.w485728
    exact ⟨h.1, mono _ _ _ _ _ _ _ _ _ _ h.2 (hN.w216088 (by decide)) le_rfl le_rfl⟩
'''),
        (73, 77, r'''    w370594 := soften hy₀
    w595336 := (soften hy₀).v290810 hN Sum.inl_injective (fun _ _ => rfl) hw
    w377796 := ⟨w181829, soften hyp⟩
    w000284 := fun ω => soften (hΘ ω).2.1
    w801304 := fun ω => (soften (hΘ ω).2.1).v290810 hN (w779453 hs)
'''),
        (83, 83, r'''      (w717301 K dep τ) R.yp 28 := by
'''),
        (119, 119, r'''        (K.π / (K.Q : ℝ) ^ 20) (m * K.w717789 27))
'''),
    ]),
    "M19756": ("772890a855cb61b1cb1eccffc0291aed25c6c70d79bf673b941b701a5988400c", [
        (48, 51, r'''  have hk₃ : 2 * (19 * (Nat.log 2 K.Q + 1)) ≤ 10 * K.Q := by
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
  have hslog : 8 * (2 * (19 * (Nat.log 2 K.Q + 1))) = logFactor K.Q := by
    unfold logFactor
    ring
  generalize 19 * (Nat.log 2 K.Q + 1) = k at hk₁ hk₂ hk₃ hslog
'''),
        (54, 54, r'''  have w792315 : ((2 * k : ℕ) : ℝ) ≤ 10 * K.Q := by exact_mod_cast hk₃
'''),
        (83, 83, r'''    have e₃ : 2 * ((2 * k : ℕ) : ℝ) * K.level.w068945 ≤ 2 * (10 * K.Q) * K.μ := by
'''),
        (88, 88, r'''  have ha : 0 ≤ (K.Q : ℝ) ^ 7 * K.w014017 * K.J := by
'''),
        (90, 91, r'''  have ha' : 0 ≤ K.w717789 40 * K.J := mul_nonneg (h.w978070 40).le h.w705503.le
  have hp := logFactor_pos K.Q
  have hpos := div_nonneg ha hp.le
  have main := w797374 K.level R.I _ _ _ _ (hg.v739766 h hs) hpos ha'
'''),
        (124, 124, r'''          div_le_div_of_nonneg_left (by have := h.w355061; have := h.w705503; positivity) (h.w108856 19) w107816
'''),
        (129, 129, r'''  have c₁ : ((K.Q : ℝ) ^ 7 * K.w014017 * K.J / logFactor K.Q / 2 ^ k + 2 * (K.w717789 40 * K.J) +
'''),
        (131, 130, r'''    have ht : (K.Q : ℝ) ^ 7 * K.w014017 * K.J ≤ (K.Q : ℝ) ^ 8 * K.w014017 * K.J :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.w360916 (by decide)) h.w355061.le) h.w705503.le
    have htt := (div_le_self ha ((by norm_num : (1:ℝ) ≤ 2).trans (logFactor_two K.Q))).trans ht
    have c₀ := (div_le_div_of_nonneg_right htt (by positivity : (0:ℝ) ≤ 2^k)).trans c₀
'''),
        (132, 132, r'''    linarith [hE (i := 11) (j := 40) (by norm_num), w745764 (i := 10) (j := 11) (by norm_num),
'''),
        (134, 153, r'''  have hB : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 7 * K.w014017 * K.J / logFactor K.Q +
      2 * (K.w717789 40 * K.J)) ≤ (K.Q : ℝ) ^ 7 * K.w014017 * K.J := by
    have small : 8 * ((2 * k : ℕ) : ℝ) = logFactor K.Q := by exact_mod_cast hslog
    have dlo := h.w057182 (i := 0) (j := 40) (by decide)
    rw [K.w346492] at dlo
    have d := mul_le_mul_of_nonneg_right dlo h.w705503.le
    have e := (logFactor_le h).trans (le_self_pow₀ h.w521076 (by decide : 7 ≠ 0))
    have ee : 2 * (K.w717789 40 * K.J) ≤ (K.Q : ℝ) ^ 7 * K.w014017 * K.J / logFactor K.Q := by
      rw [le_div_iff₀ hp,mul_assoc ((K.Q : ℝ)^7),mul_comm ((K.Q : ℝ)^7)]
      exact mul_le_mul (by linarith only [d,ha']) e hp.le (mul_pos h.w355061 h.w705503).le
    calc _ ≤ (4 * ((2 * k : ℕ) : ℝ)) * (2 * ((K.Q : ℝ) ^ 7 * K.w014017 * K.J / logFactor K.Q)) :=
            mul_le_mul_of_nonneg_left (by linarith only [ee]) (by positivity)
         _ = (8 * ((2 * k : ℕ) : ℝ)) * ((K.Q : ℝ) ^ 7 * K.w014017 * K.J / logFactor K.Q) := by ring
         _ = (K.Q : ℝ) ^ 7 * K.w014017 * K.J := by rw [small];field_simp
  have c₂ : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 7 * K.w014017 * K.J / logFactor K.Q +
      2 * (K.w717789 40 * K.J)) * K.level.w675907 ≤ K.w717789 53 * K.J :=
    calc _ ≤ 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 7 * K.w014017 * K.J / logFactor K.Q +
          2 * (K.w717789 40 * K.J)) * (1 / (K.Q : ℝ) ^ 60) :=
'''),
        (155, 155, r'''      _ ≤ (K.Q : ℝ) ^ 7 * K.w014017 * K.J * (1 / (K.Q : ℝ) ^ 60) :=
'''),
        (157, 157, r'''      _ = K.w717789 53 * K.J := by
'''),
        (161, 161, r'''  have c₃ : K.w717789 53 * K.J + K.J / (K.Q : ℝ) ^ 60 ≤ K.w717789 40 * K.J := by
'''),
        (166, 166, r'''    linarith [hE (i := 41) (j := 53) (by norm_num), hE (i := 41) (j := 60) (by norm_num),
'''),
    ]),
    "M20073": ("e522f5a1ddb9b7d02dcf34b8e864838744b215b9a82b16792f21885347ccc1f9", [
        (116, 115, r'''      largeQ := h.largeQ
      short := h.short
'''),
        (136, 136, r'''    change 0 ≤ S.w199728 ∧ S.w199728 * 704 ≤ (S.lam : ℝ) / (Q : ℝ) ^ 36
'''),
        (142, 144, r'''    have w895711 : 64 * (Q : ℝ) ^ 41 ≤ t ^ 2 := by
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) ht _)
      rw [← pow_mul]
      exact (mul_le_mul_of_nonneg_right (by linarith : (64:ℝ) ≤ Q) (by positivity)).trans
        (by rw [← pow_succ']; exact pow_le_pow_right₀ w094685 (by decide))
    have hq100 : (100:ℝ) ≤ Q := by exact_mod_cast h.w118401
    have e0' : 0 ≤ S.w199728 := e0
    refine le_trans (b := S.w199728 * (Q : ℝ) * 32) (by
      linarith only [e0',mul_le_mul_of_nonneg_left hq100 e0']) ?_
    refine le_trans (b := (S.lam : ℝ) / (Q : ℝ) ^ 39) ?_
      (div_le_div_of_nonneg_left S.lam.2 (by positivity) (pow_le_pow_right₀ w094685 (by decide)))
    calc S.w199728 * (Q : ℝ) * 32 ≤ (2 * Q * S.lam / t ^ 2) * (Q : ℝ) * 32 := by
'''),
        (146, 148, r'''      _ ≤ (S.lam : ℝ) / (Q : ℝ) ^ 39 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        calc 2 * (Q : ℝ) * S.lam * Q * 32 * (Q : ℝ) ^ 39 = S.lam * (64 * (Q : ℝ) ^ 41) := by
'''),
    ]),
    "M21430": ("d911ad200420b1cbd8446e9dd74c5541e938e1e5fcec08bf92eaefd0842f7318", [
        (18, 18, r'''    ℓ * (N * K.w717789 50 * X₀ + K.w717789 28 * (w974918 + 2 * (N * K.w717789 50)) + 1) ≤
'''),
        (26, 27, r'''  have w776187 : (K.Q : ℝ) ^ 5 * K.w717789 41 = K.w717789 36 := h.w257874 rfl
  have eL : K.w861225 * K.w717789 28 = K.w717789 41 * K.J := K.w760867 28
'''),
        (29, 29, r'''  have w264636 := (h.w978070 28).le
'''),
        (37, 37, r'''  have b₂ : ℓ * (K.w717789 28 * (w974918 + 2 * (N * K.w717789 50))) ≤ K.w717789 36 * P := by
'''),
        (39, 40, r'''    have w376242 : (K.Q : ℝ) + 2 ≤ (K.Q : ℝ) ^ 5 := by
      have := h.w473987 (i := 1) (j := 5) (by norm_num)
'''),
        (42, 43, r'''    calc ℓ * (K.w717789 28 * (w974918 + 2 * (N * K.w717789 50)))
        ≤ K.w861225 * (K.w717789 28 * (N * (K.Q * K.w014017) + 2 * (N * K.w014017))) :=
'''),
        (47, 47, r'''      _ = K.w717789 41 * ((K.Q : ℝ) + 2) * P := by
'''),
        (49, 52, r'''      _ ≤ K.w717789 41 * (K.Q : ℝ) ^ 5 * P :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w376242 (h.w978070 41).le) hP0
      _ = K.w717789 36 * P := by rw [← w776187]; ring
  have b₃ : ℓ ≤ K.w717789 36 * P := by
'''),
        (54, 54, r'''    have h1 : 1 ≤ K.w717789 36 * N * K.w014017 :=
'''),
        (58, 60, r'''      _ ≤ K.w717789 36 * N * K.w014017 * K.J := le_mul_of_one_le_left w513829.le h1
      _ = K.w717789 36 * P := by ring
  have hm : 2 * K.w717789 10 + 3 * K.w717789 36 ≤ K.w717789 9 := by
'''),
        (62, 64, r'''    have c₂ := h.w057182 (i := 35) (j := 36) (by norm_num)
    have c₃ := h.w216088 (i := 9) (j := 35) (by norm_num)
    linarith [h.w978070 10, h.w978070 36]
'''),
        (66, 66, r'''  have w325837 := mul_nonneg (h.w978070 36).le hP0
  have hb := mul_le_mul_of_nonneg_right (h.w216088 (by decide : 36 ≤ 42)) hP0
'''),
        (152, 152, r'''  have w040182 : dist (w327204 • R.v922057 q m) (R.v922057 q m) ≤ m * (3 * K.w717789 28) :=
'''),
        (171, 172, r'''    have w776187 := K.w760867 28
    have w153027 : K.w717789 41 ≤ K.w717789 11 := h.w216088 (by norm_num)
'''),
        (174, 174, r'''    have hB : 0 ≤ 4 * ((K.Q : ℝ) ^ 2 * K.w014017) + 3 * K.w717789 28 :=
'''),
        (176, 176, r'''        (mul_nonneg (by norm_num) (h.w978070 28).le)
'''),
        (179, 179, r'''            m * (3 * K.w717789 28)) :=
'''),
        (181, 181, r'''      _ = (m * Real.log (q : ℕ)) * (4 * ((K.Q : ℝ) ^ 2 * K.w014017) + 3 * K.w717789 28) := by
'''),
        (183, 183, r'''      _ ≤ K.w861225 * (4 * ((K.Q : ℝ) ^ 2 * K.w014017) + 3 * K.w717789 28) :=
'''),
        (185, 185, r'''      _ = (4 * K.w717789 11 + 3 * K.w717789 41) * K.J := by
'''),
    ]),
    "M24522": ("4781903ec39eabdeda86ceca7266ea3a410f9f92a9d3d0ae7bec08f1aa4440e0", [
        (328, 328, r'''    (pre : w403962.w816080.w062365 S b C J t (100 * m ^ 3)) (narrow : Fintype.card (w439130.G.w036615 T.dep) ≤ 22) (hH : w541061.v724991 T s m) (hl : ∀ r ∈ T.rules, 0 ≤ w441847 r.z ∧ w441847 r.z ≤ T.k)
'''),
        (331, 331, r'''  w807575 hH hl w632629 (w363199 pre narrow hH tol (fun x hx => (ok.1 x hx).1) ok.2.1)
'''),
    ]),
    "M38777": ("f7cdf08adfa509be1ec72f26a31aaa5ba96d4519cfa1cfacdaa5b592466ec86c", [
        (52, 52, r'''      m * (7 / 10 * (K.Q : ℝ) ^ 2 * K.w014017 + (K.w717789 28 + K.w717789 28 + 1)) := by
'''),
        (61, 62, r'''  have e1 : (K.Q : ℝ) ^ 15 * (m * K.w717789 27) = m * K.w717789 12 := by
    rw [mul_left_comm, h.w257874 (a := 15) (i := 12) rfl]
'''),
        (64, 65, r'''  have w360717 := h.w216088 (i := 0) (j := 12) (by norm_num)
  have w264636 := h.w216088 (i := 0) (j := 28) (by norm_num)
'''),
        (67, 68, r'''  have hunit : K.w717789 12 +
      2 * (7 / 10 * (K.Q : ℝ) ^ 2 * K.w014017 + (K.w717789 28 + K.w717789 28 + 1)) ≤
'''),
        (72, 72, r'''    (mul_nonneg hm (h.w978070 27).le) hg.step).w340776 (R.v922057 q m)).mono hp ?_
'''),
        (79, 79, r'''    dist (g • R.v922057 q m) (R.v922057 q m) ≤ m * (3 * K.w717789 28) := by
'''),
        (87, 88, r'''  have : dist (g • R.y₀) R.y₀ ≤ 3 * K.w717789 28 := by
    linarith [(abs_le.1 hy.1).2, hy.2.2.2.2, h.w823120 (i := 28) (by decide)]
'''),
        (102, 106, r'''  have hp := logFactor_pos K.Q
  have w153027 : K.w717789 41 * K.J ≤
      (K.Q : ℝ) ^ 7 * K.w014017 * K.J * (1/4) / logFactor K.Q := by
    rw [le_div_iff₀ hp]
    have h1 := h.w216088 (i := 0) (j := 41) (by norm_num)
    rw [K.w346492] at h1
    have h2 : 4 * (logFactor K.Q : ℝ) ≤ (K.Q : ℝ)^7 :=
      le_trans (by nlinarith only [logFactor_small h,logFactor_two K.Q]) (le_self_pow₀ h.w521076 (by decide : 7 ≠ 0))
    calc _ ≤ K.w014017 * K.J * ((K.Q : ℝ)^7 / 4) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1 h.w705503.le)
              (by linarith only [h2]) hp.le (mul_pos h.w355061 h.w705503).le
         _ = _ := by ring
'''),
        (110, 110, r'''    _ ≤ K.w861225 * (w982958.w530450 K.level (w507064 K dep τ) 0 + K.w717789                                28) :=
'''),
        (115, 115, r'''    _ = K.w861225 * w982958.w530450 K.level (w507064 K dep τ) 0 + K.w717789                                 41 *
'''),
        (118, 119, r'''    _ ≤ (K.Q : ℝ) ^ 7 * K.w014017 * K.J / logFactor K.Q := by
        refine (add_le_add (short_norm h hs) w153027).trans_eq ?_
        ring
'''),
        (123, 123, r'''      ((K.Q : ℝ) ^ 7 * K.w014017 * K.J / logFactor K.Q) (K.w717789 40 * K.J) (K.J / (K.Q : ℝ) ^ 60) := by
'''),
        (151, 151, r'''        ≤ K.w717789 40 * K.J * w225675 y.w219048 := by
'''),
        (154, 160, r'''          ≤ Real.log ((q : ℕ) : ℝ) * (w225675 y.w219048 * (m * (3 * K.w717789 28))) := by gcongr
        _ = (m * Real.log ((q : ℕ) : ℝ)) * (3 * K.w717789 28) * w225675 y.w219048 := by ring
        _ ≤ K.w861225 * (3 * K.w717789 28) * w225675 y.w219048 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (hg.hi.trans (sub_le_self _ h.w169921.1))
            (mul_nonneg (by norm_num) (h.w978070 28).le)) hn
        _ = (3 * K.w717789 41) * K.J * w225675 y.w219048 := by
          rw [mul_left_comm K.w861225, K.w760867]; ring
        _ ≤ K.w717789 40 * K.J * w225675 y.w219048 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by linarith [h.w057182 (show 40 < 41 by decide),h.w978070 41]) h.w705503.le) hn
    change -w620020.w680012 d q (R.v922057 q m) y - K.w717789 40 * K.J * w225675 y.w219048 ≤
'''),
        (167, 167, r'''      _ ≤ (K.Q : ℝ) ^ 7 * K.w014017 * K.J / logFactor K.Q * w225675 y.w219048 :=
'''),
    ]),
    "M39455": ("0466be6edbbc9e84db26b8f73b65bd67bc84886568b0ed87857a5299b26d1bb4", [
        (39, 39, r'''theorem w753056 (K : w403962.w816080.w444176 d T.n) (hK : K.w141924) (hT : w541061.v724991 T s m) (hQ : K.Q = 100 * m ^ 3) (narrow : Fintype.card (w439130.G.w036615 T.dep) ≤ 22)
'''),
        (43, 43, r'''  obtain ⟨w800729, hlen, -⟩ := w403962.w816080.w062109 (K := K) (w510588 hT) hQ narrow
'''),
        (57, 57, r'''  obtain ⟨L, hL⟩ := V.w291609 T s m Q' y e hK (w510588 hT) hQ hQ' narrow hy fun r hr =>
'''),
        (131, 131, r'''theorem w363199 {S : w403962.w361980 d T.n} {b C : ℕ} {J t : ℝ} (pre : w403962.w816080.w062365 S b C J t (100 * m ^ 3)) (narrow : Fintype.card (w439130.G.w036615 T.dep) ≤ 22)
'''),
        (136, 136, r'''    hT rfl narrow tol hw hsum
'''),
    ]),
    "M40186": ("fe6797ef362af265633a7fe14112be7d1412efbe066f54850b79bd0dfccfccd1", [
        (128, 130, r'''  have w251242 : (K.k : ℝ) * (2 * K.w717789 54) ≤ K.k * K.w717789 52 := by
    have := hN.w057182 (i := 52) (j := 54) (by norm_num)
    have := hN.w978070 54
'''),
        (133, 133, r'''  have w634409 : (K.k : ℝ) * (2 * K.w717789 54) ≤ K.k * K.w717789 50 :=
'''),
        (238, 238, r'''  have w223115 := hN.w402796 zero_le_one (i := 4) (j := 24) (by norm_num)
'''),
    ]),
    "M44105": ("67fd6c08cd4b778aedff0a3989d4a06f33cf2c9e7536469a5a2fc81f380cfb6a", [
        (123, 123, r'''  have w032394_small : K.w717789 60 + 1 + K.w014017 * √(n / K.k) ≤ 2 * K.w717789 60 := by
'''),
        (135, 134, r'''  have w032394 : K.w717789 28 + 1 + K.w014017 * √(n / K.k) ≤ 2 * K.w717789 28 := by
    linarith [hN.w216088 (show 28 ≤ 60 by decide)]
'''),
    ]),
    "M54083": ("de1a69cc617fd268f32f55ceb26801b2430e5f40f6e95857421f83182417674e", [
        (71, 71, r'''    (hc : K.w325583 Z z α γ a y 28) :
'''),
        (75, 75, r'''        (K.π / (K.Q : ℝ) ^ 20) (m * K.w717789 27) := by
'''),
        (79, 79, r'''  have w424931 := (w424931 q hqW w713750 m).trans (mul_le_mul_of_nonneg_left (hb.w216088 (show 28 ≤ 60 by decide)) m.cast_nonneg)
'''),
        (111, 111, r'''  have he1 : 1 ≤ K.w717789 28 := hb.w823120 (by decide)
'''),
        (120, 120, r'''  have w160042 : dist y ((K.k : ℝ≥0)⁻¹ • f 0) ≤ 4 * K.w717789 28 :=
'''),
        (123, 123, r'''      (K.k * K.w717789 28) 99 1 :=
'''),
        (128, 128, r'''  have A1 : dist (g • y) ((K.k : ℝ≥0)⁻¹ • f u) ≤ 4 * K.w717789 28 :=
'''),
        (138, 138, r'''  have w620640 := mul_le_mul_of_nonneg_left (hb.w057182 (show 27 < 28 by norm_num))
'''),
        (140, 141, r'''  have w049095 : 0 ≤ (m : ℝ) * K.w717789 28 :=
    mul_nonneg (Nat.cast_nonneg m) (hb.w978070 28).le
'''),
        (145, 146, r'''    _ ≤ m * (4 * K.w717789 28) + m * K.w717789 28 + m * (4 * K.w717789 28) := by gcongr
    _ ≤ m * K.w717789 27 := by linarith
'''),
    ]),
    "M60317": ("7a7c152bb3ef2ae24a99b46de785aabc2306e00baf79d5427d4e6100d93c575b", [
        (131, 133, r'''theorem short_norm (h : K.w919035) (hs : w554842 K dep τ) :
    K.w861225 * w982958.w530450 K.level (w507064 K dep τ) 0 ≤ (K.Q : ℝ) ^ 7 *
        K.w014017 * K.J * (3/4) / logFactor K.Q := by
'''),
        (135, 138, r'''  have hc' : (Fintype.card (w036615 dep) : ℝ) ≤ 22 := by exact_mod_cast hs.narrow
  have hp := logFactor_pos K.Q
  have hM : (K.Q : ℝ) ^ 13 + K.Q + 1 ≤ 21 / 20 * (K.Q : ℝ) ^ 13 := by
    have t := h.w473987 (i:=1) (j:=13) (by decide)
    rw [pow_one] at t
    linarith only [t,h.w768790]
  have hn : (n:ℝ) ≤ 2 := by exact_mod_cast h.short
  have hnκ : (n:ℝ) * K.level.κ ≤ 4 / 5 * K.w014017^2 :=
    calc _ ≤ 2 * (2 / 5 * K.w014017^2) :=
          mul_le_mul hn (h.w001460.2.1.trans h.w001460.2.2) (by linarith [h.w001460.1,sq_nonneg K.w014017]) (by norm_num)
         _ = _ := by ring
  have w094685 : (K.Q : ℝ) ^ 13 + 1 ≤ 21 / 20 * (K.Q : ℝ) ^ 13 := by linarith [h.w768790]
  have hgd : w982958.w530450 K.level (w507064 K dep τ) 0 ≤ (K.Q : ℝ) ^ 20 * K.w014017
      * (3/4) / logFactor K.Q := by
'''),
        (158, 158, r'''      have w405886 : 0 ≤ (K.Q : ℝ) ^ 40 * K.w014017 ^ 2 := by positivity
'''),
        (161, 163, r'''          ≤ (4 / 5 * K.w014017 ^ 2) *
              (22 * (21 / 20 * (K.Q : ℝ) ^ 13) * (21 / 20 * (K.Q : ℝ) ^ 13) ^ 2) := by
            refine mul_le_mul hnκ ?_ (by positivity) (by positivity)
'''),
        (165, 166, r'''        _ ≤ ((K.Q : ℝ) ^ 20 * K.w014017 * (3/4) / logFactor K.Q) ^ 2 := by
            rw [div_pow, le_div_iff₀ (by positivity)]
            have hu := mul_le_mul_of_nonneg_right (logFactor_small h)
              (by positivity : 0 ≤ (K.Q : ℝ)^39 * K.w014017^2)
            linarith only [hu,w405886]
'''),
        (168, 168, r'''      ≤ K.w861225 * ((K.Q : ℝ) ^ 20 * K.w014017 * (3/4) / logFactor K.Q) := by
'''),
        (170, 170, r'''    _ = (K.Q : ℝ) ^ 13 * K.w861225 * ((K.Q : ℝ) ^ 7 * K.w014017 * (3/4) / logFactor K.Q) := by ring
'''),
        (172, 171, r'''
theorem w404939 (h : K.w919035) (hs : w554842 K dep τ) :
    K.w861225 * w982958.w530450 K.level (w507064 K dep τ) 0 ≤ (K.Q : ℝ) ^ 8 *
        K.w014017 * K.J / 2 := by
  refine le_trans ((short_norm h hs).trans
    (div_le_self (by have := h.w355061; have := h.w705503; positivity)
      (le_trans (by norm_num) (logFactor_two K.Q)))) ?_
  have hq := h.w768790
  have hpos : 0 ≤ (K.Q:ℝ)^7 * K.w014017 * K.J :=
    mul_nonneg (mul_nonneg (by positivity) h.w355061.le) h.w705503.le
  rw [pow_succ' (K.Q:ℝ) 7]
  linarith only [mul_le_mul_of_nonneg_right hq hpos,hpos]
'''),
        (272, 271, r'''theorem label_mass (hs : w554842 K dep τ) (s t : w036615 dep → ℝ≥0)
    (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 44 := by
  have hc : (Fintype.card (w036615 dep) : ℝ) ≤ 22 := by exact_mod_cast hs.narrow
  have hcard : ∑ _x : w536022 dep, (1 : ℝ) = 2 * Fintype.card (w036615 dep) := by
    simp [Fintype.card_prod]
    ring
  calc ∑ x, (G.wt (n := n) dep s t x : ℝ)
          = ∑ α : w536022 dep, ∑ j : Fin n, (G.wt dep s t (α, j) : ℝ) := Fintype.sum_prod_type _
      _ ≤ ∑ _α : w536022 dep, (1 : ℝ) := by
          gcongr with α
          exact (Finset.sum_le_sum fun j _ => w899580 hst α.1 α.2 j).trans
            (w322695 zero_le_one _)
      _ = 2 * Fintype.card (w036615 dep) := hcard
      _ ≤ 44 := by linarith

'''),
    ]),
    "M61457": ("40c90af74b51dec83fdd0461299bf2374fd9b8886d0b471d349d84d840eb69eb", [
        (40, 40, r'''  have w474264 := h.w823120 (i := 28) (by norm_num)
'''),
        (51, 51, r'''    have hdist : dist (g • (R.y₀ ⊞₂ R.Θ ω)) (R.y₀ ⊞₂ R.Θ ω) ≤ 7 * K.w717789 28 := by
'''),
        (55, 55, r'''    have w040236 : dist (g • R.w368079 q m ω) (R.w368079 q m ω) ≤ m * (7 * K.w717789 28) := by
'''),
        (63, 63, r'''    have w776187 := h.w057182 (i := 10) (j := 41) (by norm_num)
'''),
        (65, 65, r'''        ≤ (m * Real.log (q : ℕ)) * (7 * K.w717789 28) := by
'''),
        (67, 69, r'''      _ ≤ K.w861225 * (7 * K.w717789 28) := by gcongr
      _ = 7 * (K.w717789 41 * K.J) := by rw [mul_left_comm, K.w760867]
      _ ≤ K.w717789 10 * K.J := by nlinarith [h.w705503, h.w978070 41]
'''),
    ]),
    "M70656": ("082c691c6363f4df05b5ddd3442f76be21296c5147aa4dd74ca40a4a957d9fad", [
        (39, 39, r'''  have w778871 := h.w257874 (a := 7) (i := 43) (j := 50) rfl
'''),
        (43, 43, r'''  have w773800 := h.w057182 (show 9 < 43 by norm_num)
'''),
        (57, 58, r'''  have a2 : (K.Q : ℝ) ^ 7 * K.w014017 * K.J * (N * K.w717789 50) =
      K.w717789 43 * (N * K.J * K.w014017) := by
'''),
        (67, 67, r'''    (hx : K.w876224 a.frame w x (K.w717789 54) 100 1) (hn : w225675 x.w219048 ≤ K.Q * K.w014017)
'''),
        (81, 81, r'''  have w305054 : v288354.w836350 K.level a.frame r (K.w717789 54) (10 * K.π)
'''),
        (89, 89, r'''    (h.w978070 54).le w305054
'''),
        (94, 94, r'''  have w861758 := h.w257874 (a := 7) (i := 47) (j := 54) rfl
'''),
        (103, 104, r'''  have t2 : (K.Q : ℝ) ^ 7 * K.w014017 * K.J * K.w717789 54 =
      K.w717789 47 * (K.w014017 * K.J) := by
'''),
        (108, 108, r'''  have w748634 := mul_le_mul_of_nonneg_right (h.w057182 (show 9 < 47 by norm_num)) hP
'''),
        (132, 133, r'''      K.w876224 a.frame (G.wt dep s t) y (K.w717789 54) 100 1 ∧
      d.D y ≤ K.w557612 a.w683768 (G.wt dep s t) + K.w717789 9 * K.w014017 * K.J ∧
'''),
        (170, 170, r'''  refine ⟨y, hy.1.1, fun _ => ⟨w181829,
    hy.mono hK (hK.w216088 (by decide : 54 ≤ 60)) le_rfl le_rfl, hD.trans (add_le_add le_rfl w773342), ?_, ?_⟩⟩
'''),
    ]),
    "M72146": ("a0e0c2579d680f68dae854df6c4b133f0ada274934ecf44ff18447699c0b9708", [
        (177, 177, r'''    (h.w216088 (by norm_num : 52 ≤ 54)) (by norm_num : 90 ≤ 99) le_rfl
'''),
        (185, 185, r'''        ^ 24) 3 :=
'''),
        (193, 193, r'''        ^ 24) 3 ∧
'''),
        (195, 195, r'''        (1 / (K.Q : ℝ) ^ 24) 3) := by
'''),
        (203, 203, r'''    a.w122264 (V.w130487 x) (V.w652067 x) (1 / (K.Q : ℝ) ^ 24) 3 ∧
'''),
        (220, 220, r'''  have h32 : 1 / (K.Q : ℝ) ^ 24 ≤ 1 / (K.Q : ℝ) ^ 4 :=
'''),
    ]),
    "M79862": ("457f88100d90730d15620df82badd43d09db3f2342786df27b792fa54bd920c5", [
        (65, 65, r'''    linarith [(abs_le.1 w420811).2, w485201 28, w485201 37, hQl two_pos]
'''),
    ]),
    "M86149": ("51e94d254025b50c667baad6a8756c67ef3a1ecf613019f0e4a6d71482756359", [
        (30, 30, r'''    w * (1 / q ^ 24 + 1 / q ^ 60) ≤ (1 / q ^ 11) ^ 2 := by
'''),
        (32, 32, r'''  have h₁ : 1 / q ^ 60 ≤ 1 / q ^ 24 :=
'''),
        (34, 37, r'''  have h₂ : q * (2 / q ^ 24) = 2 / q ^ 23 := by field_simp
  have h₃ : (1 / q ^ 11) ^ 2 = q / q ^ 23 := by field_simp
  calc w * (1 / q ^ 24 + 1 / q ^ 60) ≤ q * (2 / q ^ 24) :=
        mul_le_mul hw (by linarith [show 2 / q ^ 24 = 1 / q ^ 24 + 1 / q ^ 24 by ring])
'''),
        (39, 39, r'''    _ ≤ (1 / q ^ 11) ^ 2 := by
'''),
        (71, 71, r'''        (K.Q : ℝ) ^ 7 * K.w014017 * (K.w717789 54 + k / (K.Q : ℝ) ^ 11 + K.level.w675907)
'''),
        (78, 82, r'''  have e₁ : (K.Q : ℝ) ^ 7 * K.w717789 54 = K.w717789 47 := h.w257874 rfl
  have e₂ : (K.Q : ℝ) ^ 7 * K.w717789 15 = K.w717789 8 := h.w257874 rfl
  have e₃ : k / (K.Q : ℝ) ^ 11 ≤ 2 * K.w717789 15 := by
    rw [div_le_iff₀ (h.w108856 11)]
    have : (K.Q : ℝ) ^ 11 * K.w717789 15 = K.w717789 4 := h.w257874 rfl
'''),
        (84, 84, r'''  have e₄ : K.w014017 * K.level.w675907 ≤ K.w717789 54 := by
    refine le_trans ?_ (h.w216088 (by decide : 54 ≤ 60))
'''),
        (87, 89, r'''  have f₁ := mul_le_mul_of_nonneg_left e₃ (by positivity : (0 : ℝ) ≤ (K.Q : ℝ) ^ 7 * K.w014017)
  have f₂ := mul_le_mul_of_nonneg_left e₄ (h.w108856 7).le
  have f₃ : (K.Q : ℝ) ^ 7 * K.w014017 * (2 * K.w717789 15) =
'''),
        (92, 92, r'''  have f₄ : (K.Q : ℝ) ^ 7 * K.w014017 * (K.w717789 54 + k / (K.Q : ℝ) ^ 11 +
'''),
        (94, 96, r'''      K.w014017 * ((K.Q : ℝ) ^ 7 * K.w717789 54) +
        (K.Q : ℝ) ^ 7 * K.w014017 * (k / (K.Q : ℝ) ^ 11) +
        (K.Q : ℝ) ^ 7 * (K.w014017 * K.level.w675907) := by ring
'''),
        (109, 109, r'''  have w319233 := mul_le_mul_of_nonneg_left (h.w057182 (by norm_num : 7 < 47)) w378092.le
'''),
        (111, 111, r'''  have w114470 := h.w057182 (show 7 < 47 by norm_num)
'''),
        (126, 126, r'''        (N / (K.Q : ℝ) ^ 11) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ) := by
'''),
        (171, 171, r'''  have w074124 := w546358 K.level a.frame y _ _ _ (K.w717789 54) (10 * K.π) K.μ (hrp.w130928 h) le_rfl
'''),
        (173, 173, r'''  have w661166 := w546358 K.level a.frame _ _ _ _ (k / (K.Q : ℝ) ^ 11) (10 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
'''),
        (182, 182, r'''    (add_nonneg (add_nonneg (h.w978070 54).le (by positivity)) (Real.sqrt_nonneg _)) w800729
'''),
    ]),
    "M88351": ("f31adf03efb84246e537ef8478bf5c70f7f5c1898956cb73906bf3d1946afd26", [
        (30, 39, r''''''),
        (71, 71, r'''    a.w122264 (y.step l) (a.w696550 z s t b) (1 / (K.Q : ℝ) ^ 24 + 2 * δ / K.w014017)
'''),
        (156, 157, r'''  have hr : 0 < K.w717789 24 / 6 := div_pos (h.w978070 _) (by norm_num)
  have hR := w751008 A P y' w v e (K.w717789 24 / 6) ((l : ℝ) / N) w598398 hr hnorm w469865
'''),
        (166, 170, r'''  have he : 15 * e ≤ K.w717789 36 := by
    have w749115 := label_mass hs s t hw.1
    have w264636 := h.w057182 (show 36 < 50 by decide)
    have w125 := h.w057182 (show 50 < 52 by decide)
'''),
        (173, 179, r'''    linarith only [this,w264636,w125,h.w598881.2,(h.w978070 36).le]
  have w502249 : e / (K.w717789 24 / 6) ≤ (2 / 5) / (K.Q : ℝ) ^ 12 := by
    rw [div_le_div_iff₀ hr (h.w108856 12)]
    have := h.w257874 (a := 12) (i := 24) (j := 36) rfl
    linarith only [this,(h.w978070 24).le,mul_le_mul_of_nonneg_right he (h.w108856 12).le]
  have w886000 : 2 * (e / (K.w717789 24 / 6)) ^ 2 ≤ (1/3) / (K.Q : ℝ) ^ 24 := by
    have he0 : 0 ≤ e / (K.w717789 24 / 6) := div_nonneg (dist_nonneg.trans w469865) hr.le
'''),
        (181, 187, r'''    refine (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [div_pow, ← pow_mul, show 12*2 = (24:ℕ) by decide, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have w062432 : 2 * (K.w717789 24 / 6) / Real.sqrt (2 * Real.pi * v) ≤ (2/3) / (K.Q : ℝ) ^ 24 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) w227713) (h.w108856 24)]
    have := h.w257874 (a := 24) (i := 0) (j := 24) rfl
'''),
        (189, 190, r'''    linarith only [this,w227713]
'''),
        (194, 194, r'''    _ ≤ 1 / (K.Q : ℝ) ^ 24 + 2 * δ / K.w014017 := by
      refine add_le_add (hR.trans ?_) hshift
      refine (add_le_add w886000 w062432).trans ?_
      rw [← add_div]
      exact le_of_eq (by ring)
'''),
    ]),
    "M92248": ("ade08a6484dd0e9dfff7094230f96fb4d5a99513cca0eca9876a268f95afef9b", [
        (23, 23, r'''    {s : w560388.w816080} {m : ℕ} (hyp : w300987.w038599 T s m) (hQ : K.Q = 100 * m ^ 3) (narrow : Fintype.card (w439130.G.w036615 T.dep) ≤ 22) :
'''),
        (33, 33, r'''  refine ⟨⟨hyp.w049450.dep, hyp.w992493, ?_, narrow⟩, ?_, fun r hr => ?_⟩
'''),
    ]),
    "M97351": ("663b1baca266f6569d33359f2f447a2690cb1384501271d891bb94c0ea1e3e00", [
        (18, 17, r'''  narrow : Fintype.card (w036615 dep) ≤ 22
'''),
        (94, 98, r'''  w370594 : K.w876224 (Z ∘ Sum.inl) (w575901 K dep τ) y₀ (K.w717789 28) 100 1
  w595336 : K.w876224 Z (w507064 K dep τ) y₀ (K.w717789 28) 100 1
  w377796 : K.w077889 yp ∧ K.w876224 Z (w717301 K dep τ) yp (K.w717789 28) 100 1
  w000284 : ∀ ω, K.w876224 (Z ∘ w766202 K dep τ) (w520435 K dep τ ω) (Θ ω) (K.w717789 28) 100 1
  w801304 : ∀ ω, K.w876224 Z (w745136 K dep τ ω) (Θ ω) (K.w717789 28) 100 1
'''),
        (120, 120, r'''      (K.π / (K.Q : ℝ) ^ 20) (m * K.w717789 27)
'''),
        (142, 142, r'''def logFactor (Q : ℕ) : ℕ := 16 * (19 * (Nat.log 2 Q + 1))

theorem logFactor_two (Q : ℕ) : 2 ≤ (logFactor Q : ℝ) := by
  exact_mod_cast (show 2 ≤ logFactor Q by unfold logFactor; omega)

theorem logFactor_pos (Q : ℕ) : 0 < (logFactor Q : ℝ) := lt_of_lt_of_le (by norm_num) (logFactor_two Q)

variable {K} in
theorem logFactor_small (h : K.w919035) : 64 * (logFactor K.Q : ℝ) ^ 2 ≤ (K.Q:ℝ) := by
  have hpow (j : ℕ) (hj : 40 ≤ j) : 64 * (16 * (19 * (j + 1))) ^ 2 ≤ 2 ^ j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [pow_succ 2 j]
      nlinarith only [ih,hj,Nat.mul_le_mul hj hj]
  unfold logFactor
  have hQ := h.largeQ
  have hlog : 40 ≤ Nat.log 2 K.Q := Nat.le_log_of_pow_le (by decide) (by simpa using hQ)
  exact_mod_cast (hpow _ hlog).trans (Nat.pow_log_le_self 2 (by omega : K.Q ≠ 0))

variable {K} in
theorem logFactor_le (h : K.w919035) : (logFactor K.Q : ℝ) ≤ (K.Q:ℝ) := by
  nlinarith only [logFactor_small h,logFactor_two K.Q]

def w766658 : Prop := Real.log (q : ℕ) * dist Λ v887503.o ≤
    (K.Q : ℝ) ^ 7 * K.w014017 * K.J / logFactor K.Q
'''),
        (147, 147, r'''    -w620020.w680012 d q Λ y ≤ K.w717789 10 * K.J * w225675 y.w219048 + (K.Q : ℝ) ^ 7 *
'''),
        (234, 234, r'''    K.w876224 a.frame (G.wt dep s t) (rep s t) (K.w717789 54) 100 1 ∧
'''),
        (236, 236, r'''      K.w557612 a.w683768 (G.wt dep s t) + K.w717789 9 * K.w014017 * K.J ∧
'''),
    ]),
    "M98575": ("26cf977ade1bd017ee8ff6fc12d407219e078c76abbe07f386ddf6f5f4364ed1", [
        (124, 124, r'''      (K.w717789 54) 100 1 := fun b =>
'''),
        (127, 127, r'''    (fun b => V.rep 0 (Pi.single b 1)) r N (h.w978070 54).le hx hr Finset.univ w755268
'''),
        (153, 153, r'''    have w560937 : (N : ℝ) * K.w717789 54 = K.w717789 34 := by
'''),
        (156, 156, r'''    have w429335 : (K.Q : ℝ) ^ 15 * K.w717789 34 = K.w717789 19 := h.w257874 rfl
'''),
        (158, 159, r'''    have w558590 : K.w717789 34 ≤ u := h.w216088 (by norm_num)
    have w239270 : K.w717789 19 ≤ u := h.w216088 (by norm_num)
'''),
        (169, 169, r'''      (by linarith [h.w978070 34] : (0 : ℝ) ≤ K.w717789 34 + 1)
'''),
    ]),
    "M98938": ("145e011ce75fafc7d68f1f4e072f57a63e705c7ddc71dfe46b7d2f243b464d87", [
        (75, 75, r'''    (hyp : w300987.w038599 T s m) (hQ : K.Q = 100 * m ^ 3) (hQ' : K.Q ^ 12 ≤ Q') (narrow : Fintype.card (w439130.G.w036615 T.dep) ≤ 22)
'''),
        (83, 83, r'''  obtain ⟨hs, -, w374840⟩ := w062109 (K := K) hyp hQ narrow
'''),
    ]),
    "M99090": ("0190834532e19d1dd177fc2f67116294b5d8f6657781f47d4655f24e05f86a0c", [
        (36, 36, r'''      K.J * (2 * K.w717789 54 + 1 + 2 * K.w717789 10) + 2 * K.w717789 4 * K.J ≤
'''),
        (39, 39, r'''  have w264636 := h.w823120 (i := 54) (by decide)
'''),
        (43, 44, r'''  have h₄ := h.w057182 (i := 10) (j := 54) (by norm_num)
  have hsum : 2 * K.w717789 3 + 2 * K.w717789 4 + 5 * K.w717789 10 + 7 * K.w717789 54 ≤
'''),
        (46, 46, r'''    linarith [h.w978070 54]
'''),
        (89, 89, r'''  have hgy : dist (a.move z • y) y ≤ 2 * K.w717789 54 + 1 := by
'''),
        (91, 91, r'''    have hframe : K.w876224 a.frame (G.wt dep 0 c) (a.move z • y) (K.w717789 54) 99 1 := by
'''),
        (93, 93, r'''        (K.w717789 54) 99 1 fun β => Or.inl zero_le).1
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
