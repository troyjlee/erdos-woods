"""Specialize the Project 11 distance and height bounds for three terms.

The inputs are unchanged. The build script checks every source digest before
writing a separate tree, and Lean checks all proofs in the tree.

M14276, M20073 and M88351 change the local comparison tolerance and prove the
corresponding normal law estimate. The positive translation allows distance
error Λ/Q^48, while the negative translation retains Λ/Q^60. M44105 and M54083
check the translation and prime powers at this precision. M97351 changes the
row interface. M17789, M38777, M21430, M61457 and M79862 propagate its bounds
through the prime selection. The small-weight height error Λ² J/Q^9 is passed
through M97351 and M70656. No target theorem is supplied as an input.
"""
from hashlib import sha256

# Original SHA-256, then replacements of inclusive one-based line ranges.
# A range ending one before its start inserts lines at the start.
CHANGES = {
    "M14276": ("4f2624ea2c113ecdd789a4d38fd5b677b8411a71642199508e64a8834f3de886", [
        (73, 73, r'''  w598881 : 0 ≤ K.level.w199728 ∧ K.level.w199728 * (K.Q : ℝ) * 50 ≤ K.w717789 48
'''),
        (99, 99, r'''    (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (r : ℕ := 60) : Prop where
'''),
        (106, 106, r'''  rep : K.w876224 Z a y (K.w717789 r) 100 1
'''),
        (112, 112, r'''    (a : σ × Fin n → ℝ≥0) (y : A.M.F), K.w325583 Z z α γ a y 48 → ∃ h : ℕ → A.M.F,
'''),
        (114, 114, r'''      K.w876224 (w626543 Z α γ 1 u) ((K.k : ℝ≥0) • a) (h u) (K.k * (2 * K.w717789 48)) 98 2)
'''),
    ]),
    "M17789": ("03370a2bf4ff46f5ce1f1ce3cdcc10dc659cc45ef456e36f09d4570b12d84cb5", [
        (29, 28, r'''  have soften {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → w226370}
      {a : σ × Fin n → ℝ≥0} {y : A.M.F} (h : K.w876224 Z a y (K.w717789 60) 100 1) :
      K.w876224 Z a y (K.w717789 48) 100 1 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, mono, -⟩ := w982958.w485728
    exact ⟨h.1, mono _ _ _ _ _ _ _ _ _ _ h.2 (hN.w216088 (by decide)) le_rfl le_rfl⟩
'''),
        (73, 77, r'''    w370594 := soften hy₀
    w595336 := (soften hy₀).v290810 hN Sum.inl_injective (fun _ _ => rfl) hw
    w377796 := ⟨w181829, soften hyp⟩
    w000284 := fun ω => soften (hΘ ω).2.1
    w801304 := fun ω => (soften (hΘ ω).2.1).v290810 hN (w779453 hs)
'''),
        (83, 83, r'''      (w717301 K dep τ) R.yp 48 := by
'''),
        (119, 119, r'''        (K.π / (K.Q : ℝ) ^ 20) (m * K.w717789 47))
'''),
    ]),
    "M20073": ("e522f5a1ddb9b7d02dcf34b8e864838744b215b9a82b16792f21885347ccc1f9", [
        (136, 136, r'''    change 0 ≤ S.w199728 ∧ S.w199728 * (Q : ℝ) * 50 ≤ (S.lam : ℝ) / (Q : ℝ) ^ 48
'''),
        (142, 144, r'''    have w895711 : 100 * (Q : ℝ) ^ 50 ≤ t ^ 2 := by
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) ht _)
      rw [← pow_mul]
      exact (mul_le_mul_of_nonneg_right (by linarith : (100:ℝ) ≤ Q) (by positivity)).trans
        (by rw [← pow_succ']; exact pow_le_pow_right₀ w094685 (by decide))
    calc S.w199728 * (Q : ℝ) * 50 ≤ (2 * Q * S.lam / t ^ 2) * (Q : ℝ) * 50 := by
'''),
        (146, 148, r'''      _ ≤ (S.lam : ℝ) / (Q : ℝ) ^ 48 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        calc 2 * (Q : ℝ) * S.lam * Q * 50 * (Q : ℝ) ^ 48 = S.lam * (100 * (Q : ℝ) ^ 50) := by
'''),
    ]),
    "M21430": ("d911ad200420b1cbd8446e9dd74c5541e938e1e5fcec08bf92eaefd0842f7318", [
        (18, 18, r'''    ℓ * (N * K.w717789 50 * X₀ + K.w717789 48 * (w974918 + 2 * (N * K.w717789 50)) + 1) ≤
'''),
        (26, 27, r'''  have w776187 : (K.Q : ℝ) ^ 19 * K.w717789 61 = K.w717789 42 := h.w257874 rfl
  have eL : K.w861225 * K.w717789 48 = K.w717789 61 * K.J := K.w760867 48
'''),
        (29, 29, r'''  have w264636 := (h.w978070 48).le
'''),
        (37, 37, r'''  have b₂ : ℓ * (K.w717789 48 * (w974918 + 2 * (N * K.w717789 50))) ≤ K.w717789 42 * P := by
'''),
        (39, 40, r'''    have w376242 : (K.Q : ℝ) + 2 ≤ (K.Q : ℝ) ^ 19 := by
      have := h.w473987 (i := 1) (j := 19) (by norm_num)
'''),
        (42, 43, r'''    calc ℓ * (K.w717789 48 * (w974918 + 2 * (N * K.w717789 50)))
        ≤ K.w861225 * (K.w717789 48 * (N * (K.Q * K.w014017) + 2 * (N * K.w014017))) :=
'''),
        (47, 47, r'''      _ = K.w717789 61 * ((K.Q : ℝ) + 2) * P := by
'''),
        (49, 50, r'''      _ ≤ K.w717789 61 * (K.Q : ℝ) ^ 19 * P :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w376242 (h.w978070 61).le) hP0
'''),
        (152, 152, r'''  have w040182 : dist (w327204 • R.v922057 q m) (R.v922057 q m) ≤ m * (3 * K.w717789 48) :=
'''),
        (171, 172, r'''    have w776187 := K.w760867 48
    have w153027 : K.w717789 61 ≤ K.w717789 11 := h.w216088 (by norm_num)
'''),
        (174, 174, r'''    have hB : 0 ≤ 4 * ((K.Q : ℝ) ^ 2 * K.w014017) + 3 * K.w717789 48 :=
'''),
        (176, 176, r'''        (mul_nonneg (by norm_num) (h.w978070 48).le)
'''),
        (179, 179, r'''            m * (3 * K.w717789 48)) :=
'''),
        (181, 181, r'''      _ = (m * Real.log (q : ℕ)) * (4 * ((K.Q : ℝ) ^ 2 * K.w014017) + 3 * K.w717789 48) := by
'''),
        (183, 183, r'''      _ ≤ K.w861225 * (4 * ((K.Q : ℝ) ^ 2 * K.w014017) + 3 * K.w717789 48) :=
'''),
        (185, 185, r'''      _ = (4 * K.w717789 11 + 3 * K.w717789 61) * K.J := by
'''),
    ]),
    "M38777": ("f7cdf08adfa509be1ec72f26a31aaa5ba96d4519cfa1cfacdaa5b592466ec86c", [
        (52, 52, r'''      m * (7 / 10 * (K.Q : ℝ) ^ 2 * K.w014017 + (K.w717789 48 + K.w717789 48 + 1)) := by
'''),
        (61, 62, r'''  have e1 : (K.Q : ℝ) ^ 15 * (m * K.w717789 47) = m * K.w717789 32 := by
    rw [mul_left_comm, h.w257874 (a := 15) (i := 32) rfl]
'''),
        (64, 65, r'''  have w360717 := h.w216088 (i := 0) (j := 32) (by norm_num)
  have w264636 := h.w216088 (i := 0) (j := 48) (by norm_num)
'''),
        (67, 68, r'''  have hunit : K.w717789 32 +
      2 * (7 / 10 * (K.Q : ℝ) ^ 2 * K.w014017 + (K.w717789 48 + K.w717789 48 + 1)) ≤
'''),
        (72, 72, r'''    (mul_nonneg hm (h.w978070 47).le) hg.step).w340776 (R.v922057 q m)).mono hp ?_
'''),
        (79, 79, r'''    dist (g • R.v922057 q m) (R.v922057 q m) ≤ m * (3 * K.w717789 48) := by
'''),
        (87, 88, r'''  have : dist (g • R.y₀) R.y₀ ≤ 3 * K.w717789 48 := by
    linarith [(abs_le.1 hy.1).2, hy.2.2.2.2, h.w823120 (i := 48) (by decide)]
'''),
        (102, 103, r'''  have w153027 : K.w717789 61 * K.J ≤ (K.Q : ℝ) ^ 8 * K.w014017 / 2 * K.J := by
    have h1 := h.w216088 (i := 0) (j := 61) (by norm_num)
'''),
        (110, 110, r'''    _ ≤ K.w861225 * (w982958.w530450 K.level (w507064 K dep τ) 0 + K.w717789                                48) :=
'''),
        (115, 115, r'''    _ = K.w861225 * w982958.w530450 K.level (w507064 K dep τ) 0 + K.w717789                                 61 *
'''),
        (154, 159, r'''          ≤ Real.log ((q : ℕ) : ℝ) * (w225675 y.w219048 * (m * (3 * K.w717789 48))) := by gcongr
        _ = (m * Real.log ((q : ℕ) : ℝ)) * (3 * K.w717789 48) * w225675 y.w219048 := by ring
        _ ≤ K.w861225 * (3 * K.w717789 48) * w225675 y.w219048 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (hg.hi.trans (sub_le_self _ h.w169921.1))
            (mul_nonneg (by norm_num) (h.w978070 48).le)) hn
        _ = (3 * K.w717789 61) * K.J * w225675 y.w219048 := by
          rw [mul_left_comm K.w861225, K.w760867]; ring
        _ ≤ K.w717789 60 * K.J * w225675 y.w219048 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by linarith [h.w057182 (show 60 < 61 by decide),h.w978070 61]) h.w705503.le) hn
'''),
    ]),
    "M44105": ("67fd6c08cd4b778aedff0a3989d4a06f33cf2c9e7536469a5a2fc81f380cfb6a", [
        (123, 123, r'''  have w032394_small : K.w717789 60 + 1 + K.w014017 * √(n / K.k) ≤ 2 * K.w717789 60 := by
'''),
        (135, 134, r'''  have w032394 : K.w717789 48 + 1 + K.w014017 * √(n / K.k) ≤ 2 * K.w717789 48 := by
    linarith [hN.w216088 (show 48 ≤ 60 by decide)]
'''),
    ]),
    "M54083": ("de1a69cc617fd268f32f55ceb26801b2430e5f40f6e95857421f83182417674e", [
        (71, 71, r'''    (hc : K.w325583 Z z α γ a y 48) :
'''),
        (75, 75, r'''        (K.π / (K.Q : ℝ) ^ 20) (m * K.w717789 47) := by
'''),
        (79, 79, r'''  have w424931 := (w424931 q hqW w713750 m).trans (mul_le_mul_of_nonneg_left (hb.w216088 (show 48 ≤ 60 by decide)) m.cast_nonneg)
'''),
        (111, 111, r'''  have he1 : 1 ≤ K.w717789 48 := hb.w823120 (by decide)
'''),
        (120, 120, r'''  have w160042 : dist y ((K.k : ℝ≥0)⁻¹ • f 0) ≤ 4 * K.w717789 48 :=
'''),
        (123, 123, r'''      (K.k * K.w717789 48) 99 1 :=
'''),
        (128, 128, r'''  have A1 : dist (g • y) ((K.k : ℝ≥0)⁻¹ • f u) ≤ 4 * K.w717789 48 :=
'''),
        (138, 138, r'''  have w620640 := mul_le_mul_of_nonneg_left (hb.w057182 (show 47 < 48 by norm_num))
'''),
        (140, 141, r'''  have w049095 : 0 ≤ (m : ℝ) * K.w717789 48 :=
    mul_nonneg (Nat.cast_nonneg m) (hb.w978070 48).le
'''),
        (145, 146, r'''    _ ≤ m * (4 * K.w717789 48) + m * K.w717789 48 + m * (4 * K.w717789 48) := by gcongr
    _ ≤ m * K.w717789 47 := by linarith
'''),
    ]),
    "M61457": ("40c90af74b51dec83fdd0461299bf2374fd9b8886d0b471d349d84d840eb69eb", [
        (40, 40, r'''  have w474264 := h.w823120 (i := 48) (by norm_num)
'''),
        (51, 51, r'''    have hdist : dist (g • (R.y₀ ⊞₂ R.Θ ω)) (R.y₀ ⊞₂ R.Θ ω) ≤ 7 * K.w717789 48 := by
'''),
        (55, 55, r'''    have w040236 : dist (g • R.w368079 q m ω) (R.w368079 q m ω) ≤ m * (7 * K.w717789 48) := by
'''),
        (63, 63, r'''    have w776187 := h.w057182 (i := 10) (j := 61) (by norm_num)
'''),
        (65, 65, r'''        ≤ (m * Real.log (q : ℕ)) * (7 * K.w717789 48) := by
'''),
        (67, 69, r'''      _ ≤ K.w861225 * (7 * K.w717789 48) := by gcongr
      _ = 7 * (K.w717789 61 * K.J) := by rw [mul_left_comm, K.w760867]
      _ ≤ K.w717789 10 * K.J := by nlinarith [h.w705503, h.w978070 61]
'''),
    ]),
    "M70656": ("082c691c6363f4df05b5ddd3442f76be21296c5147aa4dd74ca40a4a957d9fad", [
        (133, 133, r'''      d.D y ≤ K.w557612 a.w683768 (G.wt dep s t) + K.w717789 9 * K.w014017 * K.J ∧
'''),
        (170, 170, r'''  refine ⟨y, hy.1.1, fun _ => ⟨w181829, hy, hD.trans (add_le_add le_rfl w773342), ?_, ?_⟩⟩
'''),
    ]),
    "M79862": ("457f88100d90730d15620df82badd43d09db3f2342786df27b792fa54bd920c5", [
        (65, 65, r'''    linarith [(abs_le.1 w420811).2, w485201 48, w485201 37, hQl two_pos]
'''),
    ]),
    "M88351": ("f31adf03efb84246e537ef8478bf5c70f7f5c1898956cb73906bf3d1946afd26", [
        (30, 39, r''''''),
        (156, 157, r'''  have hr : 0 < K.w717789 32 / 8 := div_pos (h.w978070 _) (by norm_num)
  have hR := w751008 A P y' w v e (K.w717789 32 / 8) ((l : ℝ) / N) w598398 hr hnorm w469865
'''),
        (166, 166, r'''  have he : 20 * e ≤ K.w717789 48 := by
'''),
        (168, 170, r'''    have w264636 := h.w057182 (show 48 < 52 by decide)
'''),
        (173, 179, r'''    linarith only [this,w264636,h.w598881.2]
  have w502249 : e / (K.w717789 32 / 8) ≤ (1 / 2) / (K.Q : ℝ) ^ 16 := by
    rw [div_le_div_iff₀ hr (h.w108856 16)]
    have := h.w257874 (a := 16) (i := 32) (j := 48) rfl
    linarith only [this,(h.w978070 32).le,mul_le_mul_of_nonneg_right he (h.w108856 16).le]
  have w886000 : 2 * (e / (K.w717789 32 / 8)) ^ 2 ≤ (1/2) / (K.Q : ℝ) ^ 32 := by
    have he0 : 0 ≤ e / (K.w717789 32 / 8) := div_nonneg (dist_nonneg.trans w469865) hr.le
'''),
        (181, 187, r'''    refine (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [div_pow, ← pow_mul, show 16*2 = (32:ℕ) by decide, ← mul_div_assoc]
    exact le_of_eq (by ring)
  have w062432 : 2 * (K.w717789 32 / 8) / Real.sqrt (2 * Real.pi * v) ≤ (1/2) / (K.Q : ℝ) ^ 32 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) w227713) (h.w108856 32)]
    have := h.w257874 (a := 32) (i := 0) (j := 32) rfl
'''),
        (189, 190, r'''    linarith only [this,w227713]
'''),
        (194, 194, r'''    _ ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * δ / K.w014017 := by
      refine add_le_add (hR.trans ?_) hshift
      refine (add_le_add w886000 w062432).trans ?_
      rw [← add_div]
      exact le_of_eq (by ring)
'''),
    ]),
    "M97351": ("663b1baca266f6569d33359f2f447a2690cb1384501271d891bb94c0ea1e3e00", [
        (94, 98, r'''  w370594 : K.w876224 (Z ∘ Sum.inl) (w575901 K dep τ) y₀ (K.w717789 48) 100 1
  w595336 : K.w876224 Z (w507064 K dep τ) y₀ (K.w717789 48) 100 1
  w377796 : K.w077889 yp ∧ K.w876224 Z (w717301 K dep τ) yp (K.w717789 48) 100 1
  w000284 : ∀ ω, K.w876224 (Z ∘ w766202 K dep τ) (w520435 K dep τ ω) (Θ ω) (K.w717789 48) 100 1
  w801304 : ∀ ω, K.w876224 Z (w745136 K dep τ ω) (Θ ω) (K.w717789 48) 100 1
'''),
        (120, 120, r'''      (K.π / (K.Q : ℝ) ^ 20) (m * K.w717789 47)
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
