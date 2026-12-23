import P.M40186

/-!
# A shorter averaging interval at the distinguished factor

Taking L = k⌈D₄/12⌉ retains the translation bound 60D₅J. It also
keeps the sum of the two relative errors below 9/Q⁴. For their
contribution use log u ≤ 2.01 J and the multiplier g σ ≤ σ directly.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Refine
open w357961 w357961.w075803 w903466 w439130
open w439130.G (w036615 w536022)
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867)
open w403962 w403962.w816080 w403962.w816080.v235887 w403962.w816080.v235887.v295377

variable {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : w444176 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : v235887 K dep τ}
  (V : a.v295377)

open private w540759 w962822 w774405 w819358 w783825 from P.M40186

theorem factor (hN : K.w919035) (hneg : K.w291762) (hs : w554842 K dep τ) (z : ι → ℤ) (l : ι) (u : ℕ)
    (g b : ℝ) (s : w036615 dep → ℝ≥0) (hz : a.v732368 z) (hl : dep l = 1) (w147078 : 0 < z l)
    (hu : (u : ℤ) ∣ z l) (hg : 0 ≤ g) (w298011 : g ≤ 1)
    (w721173 : ∀ β, s β = if G.w036615.v153197 β = l then 1 else 0) :
    w683092.w996999 A u (g * K.w338779) (V.w130487 ⟨z, s, 0, b⟩) (V.w130487 ⟨0, s, 0, b
        - g⟩) ≤
      (193/10)/(K.Q:ℝ)^4 * (K.w338779*K.J) := by
  obtain ⟨β₀, w509319, w116099, w885853⟩ := w819358 hl
  have w168988 : ∀ β, s β = if β = β₀ then 1 else 0 := fun β => by
    by_cases hβ : β = β₀
    · subst hβ
      simp [w721173, w509319]
    · have w061750 : G.w036615.v153197 β ≠ l := fun h' => hβ (w885853 β h')
      simp [w721173, hβ, w061750]
  have hst : ∀ β, s β ≤ 1 ∧ (0 : w036615 dep → ℝ≥0) β ≤ 1 := fun β =>
    ⟨by rw [w168988]; split_ifs <;> simp, by simp⟩
  have hw : w092124 s 0 := ⟨hst, β₀, Or.inl (by simp [w168988])⟩
  obtain ⟨w181829, hrep, hD, -, -⟩ := V.rep_spec s 0 hst
  have w425870 : w004246 (fun j : Fin n => G.wt dep s 0 ((β₀, false), j))
      fun j => G.wt dep s 0 ((β₀, true), j) := by
    convert w031312 hs β₀ 0 using 1 <;> funext j <;>
      simp [G.wt, w646265, w116099, w168988]
  have hsum : ∑ x, (G.wt (n := n) dep s 0 x : ℝ) ≤ (K.Q : ℝ) ^ 28 := by
    have h₁ := (w255425 hN hs 1 s 0 hst).2
    have h₂ : (K.Q : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 28 := hN.w360916 (by norm_num)
    nlinarith [hN.w768790]
  have w651147 := w661388 a.frame a.w683768 0 a.w024166 (a.move z)
  have w459568 : K.w325583 (w982874 (a.move z) a.frame) a.w683768 (β₀, false) (β₀, true)
      (G.wt dep s 0) (a.move z • V.rep s 0) :=
    { w024166 := w651147
      w641148 := fun δ => (a.size δ).2
      card := (w525460 hN hs).2.2
      ne := by simp
      w938749 := a.w938749 β₀
      w456294 := w181829.smul hN _ (V.w338160 s 0)
      rep := hrep.smul hN _ a.w024166.1
      w903596 := w425870
      sum_le := hsum }
  obtain ⟨f, w423081, hcon⟩ := hneg _ _ _ _ _ _ w459568
  have w436055 : (z l : ℝ) ≤ Real.exp (201/100 * K.J) := by
    have hq : (0 : ℝ) < (a.q : ℕ) := by exact_mod_cast a.q.2.pos
    have h₁ : ((a.q : ℕ) : ℝ) ^ a.w734448 l = Real.exp (a.w734448 l * Real.log (a.q : ℕ)) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    have h₂ := (a.w592179 l).2
    have h₃ : K.J / (K.Q : ℝ) ^ 12 ≤ K.J/100 :=
      div_le_div_of_nonneg_left hN.w705503.le (by norm_num)
        (hN.w768790.trans (le_self_pow₀ hN.w521076 (by decide)))
    calc (z l : ℝ) ≤ |(z l : ℝ)| := le_abs_self _
      _ ≤ ((a.q : ℕ) : ℝ) ^ a.w734448 l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := hz l
      _ = Real.exp (a.w734448 l * Real.log (a.q : ℕ) + K.J / (K.Q : ℝ) ^ 12) := by
        rw [h₁, Real.exp_add]
      _ ≤ Real.exp (201/100 * K.J) := Real.exp_le_exp.2 (by linarith only [h₂,h₃])
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) = z l := ⟨(z l).toNat, Int.toNat_of_nonneg w147078.le⟩
  have w657051 : 0 < s₀ := by omega
  have w326349 : u ∣ s₀ := by
    rw [← hs₀] at hu
    exact_mod_cast hu
  have bounded : (s₀ : ℝ) ≤ Real.exp (201/100 * K.J) := by
    have : (s₀ : ℝ) = (z l : ℝ) := by exact_mod_cast hs₀
    linarith
  have w024330 : (s₀ : ℝ) ≤ Real.exp (3*K.J) :=
    bounded.trans (Real.exp_le_exp.mpr (by linarith only [hN.w705503]))
  have w225177 : Real.log u ≤ 201/100 * K.J := by
    have : (u : ℝ) ≤ s₀ := by exact_mod_cast Nat.le_of_dvd w657051 w326349
    rw [Real.log_le_iff_le_exp (by exact_mod_cast Nat.pos_of_dvd_of_pos w326349 w657051)]
    linarith
  have w306636 : 0 < K.k := by have := hN.nodes.1; omega
  have w942730 : (0 : ℝ) < K.k := by exact_mod_cast w306636
  have p₄ := hN.w978070 4
  have hC₁ := Nat.le_ceil (K.w717789 4 / 12)
  have hC₂ := Nat.ceil_lt_add_one (by positivity : 0 ≤ K.w717789 4 / 12)
  have w163632 : 0 < ⌈K.w717789 4 / 12⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hφ : 0 ≤ g * K.w338779 := mul_nonneg hg hN.w604020.le
  have w857813 : 100 ≤ K.w717789 4 := by
    linarith only [hN.w057182 (i := 4) (j := 5) (by norm_num), hN.w823120 (i := 5) (by norm_num)]
  have w251242 : (K.k : ℝ) * (2 * K.rowRadius 33) ≤ K.k * (2 * K.rowRadius 33) := le_rfl
  have w634409 : (K.k : ℝ) * (2 * K.rowRadius 33) ≤ K.k * K.w717789 33 := by
    gcongr
    unfold w444176.rowRadius
    linarith only [hN.w978070 33]
  have w586426 : 2 ≤ K.Q ^ 10 := by
    have := hN.w811410 (i := 0) (j := 10) (by norm_num)
    simp only [pow_zero, mul_one] at this
    omega
  have w987972 : 100 ≤ K.Q ^ 9 := by
    have := hN.w811410 (i := 0) (j := 9) (by norm_num)
    simp only [pow_zero, mul_one] at this
    omega
  obtain ⟨c, hc₁, hc₂, w916902⟩ := hcon s₀ u ⌈g * K.w338779⌉₊ (K.k * ⌈K.w717789 4 / 12⌉₊)
    (K.k * V.level s 0 b - (K.k * ⌈K.w717789 4 / 12⌉₊ : ℕ)) w657051 w326349 (Nat.mul_pos w306636 w163632)
  have w865293 : (K.k : ℝ) * V.level s 0 b - K.k * ⌈K.w717789 4 / 12⌉₊ < c := by
    have : (K.k : ℤ) * V.level s 0 b - K.k * ⌈K.w717789 4 / 12⌉₊ < c := by
      push_cast at hc₁
      linarith
    exact_mod_cast this
  have w783691 : (c : ℝ) ≤ K.k * V.level s 0 b := by
    have : c ≤ (K.k : ℤ) * V.level s 0 b := by
      push_cast at hc₂
      linarith
    exact_mod_cast this
  have w568169 : (V.level s 0 b : ℝ) - ⌈K.w717789 4 / 12⌉₊ ≤ c / K.k := by
    rw [le_div_iff₀ w942730]
    linarith
  have w764590 : (c : ℝ) / K.k ≤ V.level s 0 b := by
    rw [div_le_iff₀ w942730]
    linarith
  have hw₁ := V.w281947 s 0 b
  have hw₂ := V.w281947 s 0 (b - g)
  have hG₁ : g * K.w338779 ≤ ⌈g * K.w338779⌉₊ := Nat.le_ceil _
  have hG₂ : (⌈g * K.w338779⌉₊ : ℝ) < g * K.w338779 + 1 := Nat.ceil_lt_add_one hφ
  have hd₁ : |(c : ℝ) / K.k - V.level s 0 b| ≤ 1/10 * K.w717789 4 := by
    rw [abs_le]
    constructor <;> linarith
  have w302935 : ((c - ⌈g * K.w338779⌉₊ * K.k : ℤ) : ℝ) = c - ⌈g * K.w338779⌉₊ * K.k := by
    push_cast
    ring
  have hd₂ : |((c - ⌈g * K.w338779⌉₊ * K.k : ℤ) : ℝ) / K.k - V.level s 0 (b - g)| ≤
      211/100 * K.w717789 4 := by
    rw [w302935, sub_div, mul_div_cancel_right₀ _ w942730.ne', abs_le]
    constructor <;> linarith
  have hf₀ := w423081 0 (by rw [Nat.cast_zero]; positivity)
  simp only [Nat.cast_zero, neg_zero, w540759] at hf₀
  have w253253 : K.w876224 (G.v099498 dep z a.frame) ((K.k : ℝ≥0) • G.wt dep s 0) (f 0)
      (K.k * (2 * K.rowRadius 33)) 90 2 :=
    (hf₀.w606910 (i := 97) hN (a.w299417 z hz)).mono hN w251242 (by norm_num) le_rfl
  have w266882 := hf₀.smul hN (a.move z)⁻¹ w651147.1
  rw [w774405] at w266882
  have hHL := a.w741171 hN hs K.k s 0 _ w306636 hst (w266882.mono hN w634409 (by norm_num) w586426)
  rw [w444176.w480140 _ hf₀.1.1] at hHL
  rw [w444176.w480140 _ (V.w338160 s 0)] at w916902
  have w596599 := (w423081 s₀ w024330).w606910 (i := 97) hN (w962822 (a.w299417 z hz) _ _ 1 _)
  rw [hs₀, w783825 a.frame z l β₀ w509319 w885853] at w596599
  have w500537 : ∀ β, s β ≤ (0 : w036615 dep → ℝ≥0) β ∨ Function.update z l 0 (G.w036615.v153197 β) = 0 := by
    intro β
    by_cases hβ : G.w036615.v153197 β = l
    · right
      simp [hβ]
    · left
      simp [w721173, hβ]
  have w267843 : K.w876224 (G.v099498 dep (0 : ι → ℤ) a.frame) ((K.k : ℝ≥0) • G.wt dep s 0) (f s₀)
      (K.k * (2 * K.rowRadius 33)) 90 2 := by
    rw [w444176.w067947 a.frame (0 : ι → ℤ) s 0 _ _ _ _ _ fun _ => Or.inr rfl]
    rw [w444176.w067947 a.frame (Function.update z l 0) s 0 _ _ _ _ _ w500537] at w596599
    exact w596599.mono hN w251242 (by norm_num) le_rfl
  have ts₁ := a.w813096 hN hs K.k 2 z s 0 (f 0) c (V.level s 0 b) (1/10 * K.w717789 4) w306636 hw
    w253253 hd₁
  have ts₂ := a.w813096 hN hs K.k 2 0 s 0 (f s₀) (c - ⌈g * K.w338779⌉₊ * K.k)
    (V.level s 0 (b - g)) (211/100 * K.w717789 4) w306636 hw w267843 hd₂
  rw [w302935] at ts₂
  have w824459 : a.v732368 0 := fun _ => by
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have w674005 := (w379186 hN hs V ⟨z, s, 0, b⟩ ⟨hz, hw⟩).1
  have w389710 := (w379186 hN hs V ⟨0, s, 0, b - g⟩ ⟨w824459, hw⟩).1
  have dA := w674005.w624164 hN hs ts₁ (by omega)
  have w187344 := ts₂.w624164 hN hs w389710 (by omega)
  have hmid : w683092.w996999 A u ⌈g * K.w338779⌉₊ ((f 0).step c)
      ((f s₀).step ((c : ℝ) - ⌈g * K.w338779⌉₊ * K.k)) ≤ 60 * K.w717789 5 * K.J := by
    have hX := (w683092.w574378 A u (⌈g * K.w338779⌉₊ : ℝ) ((f 0).step c)
      ((f s₀).step ((c : ℝ) - ⌈g * K.w338779⌉₊ * K.k)) (Nat.cast_nonneg _)).1
    have w578897 : (1 : ℝ) ≤ K.k * K.w717789 9 * K.w014017 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by exact_mod_cast w306636)
        (hN.w823120 (by norm_num))) hN.w416030
    have w513829 := le_mul_of_one_le_left hN.w705503.le w578897
    have w264636 : (K.k : ℝ) * (K.w717789 60 * K.w014017 * K.J) ≤
        K.k * (K.w717789 9 * K.w014017 * K.J) := by
      have := hN.w216088 (i := 9) (j := 60) (by norm_num)
      have := hN.w355061
      have := hN.w705503
      gcongr
    have hA := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC₁ w942730.le) hX
    have hD := hD.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hN.tight_le 9) hN.w355061.le) hN.w705503.le))
    have hB := mul_le_mul_of_nonneg_left hD w942730.le
    have e : (K.k : ℝ) * (K.w717789 4 / 12) * (60 * K.w717789 5 * K.J) =
        5 * (K.k * K.w717789 9 * K.w014017 * K.J) := by
      linear_combination (5 * K.k * K.J) * K.w545562 4 5
    push_cast at w916902
    refine le_of_mul_le_mul_left ?_ (mul_pos w942730 (by positivity : 0 < K.w717789 4/12))
    linarith
  have hmono := (w620020.w738696 A d a.q _ _ ts₁.1 ts₂.1).1 u _ _ hφ hG₁
  have w985744 : g * K.w338779 ≤ K.w338779 :=
    mul_le_of_le_one_left hN.w604020.le w298011
  have w223115 := hN.w402796 zero_le_one (i := 4) (j := 22) (by norm_num)
  have w038015 := hN.w402796 zero_le_one (i := 4) (j := 60) (by norm_num)
  have w308160 := hN.w355061.ne'
  have hq4 := (hN.w108856 4).ne'
  have hr₁ : 2 * (1/10 * K.w717789 4) / K.w014017 = 1/5 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [w444176.w057680]
    field_simp
    ring
  have hr₂ : 2 * (211/100 * K.w717789 4) / K.w014017 = 211/50 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [w444176.w057680]
    field_simp
    ring
  rw [hr₁] at dA
  rw [hr₂] at w187344
  have w899510 := w919496.w858848 ((f 0).step c) (V.w130487 ⟨z, s, 0, b⟩)
  have w561995 := w919496.w858848 (V.w130487 ⟨0, s, 0, b - g⟩)
    ((f s₀).step ((c : ℝ) - ⌈g * K.w338779⌉₊ * K.k))
  rw [w919496.w189959] at dA w187344
  have hrel : w919496.rel (V.w130487 ⟨z, s, 0, b⟩) ((f 0).step c) +
      w919496.rel ((f s₀).step ((c : ℝ) - ⌈g * K.w338779⌉₊ * K.k))
        (V.w130487 ⟨0, s, 0, b - g⟩) ≤ 9 * (1 / (K.Q : ℝ) ^ 4) := by
    have := hN.w108856 4
    have : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 4 := by positivity
    linarith
  have w234761 : Real.log u * (g * K.w338779) * (w919496.rel (V.w130487 ⟨z, s, 0, b⟩)
      ((f 0).step c) + w919496.rel ((f s₀).step ((c : ℝ) - ⌈g * K.w338779⌉₊ * K.k))
        (V.w130487 ⟨0, s, 0, b - g⟩)) ≤
      (181/10)/(K.Q:ℝ)^4 * (K.w338779 * K.J) := by
    have hp := hN.w604020
    have hj := hN.w705503
    have hq := hN.w108856 4
    have h₁ : Real.log u * (g * K.w338779) ≤ 201/100 * K.J * K.w338779 :=
      mul_le_mul w225177 w985744 hφ (by positivity)
    have h₂ := mul_le_mul h₁ hrel (add_nonneg (w919496.w858848 _ _) (w919496.w858848 _ _))
      (by positivity)
    refine h₂.trans ?_
    field_simp
    exact div_le_div_of_nonneg_right (by norm_num) hq.le
  have hfin : (181/10)/(K.Q:ℝ)^4 * (K.w338779*K.J) + 60 * K.w717789 5 * K.J ≤
      (193/10)/(K.Q:ℝ)^4 * (K.w338779*K.J) := by
    have h₁ := mul_le_mul_of_nonneg_right
      (hN.w057182 (i := 4) (j := 5) (by norm_num)) hN.w705503.le
    have h₂ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hN.w797536.1
      (hN.w108856 4).le) hN.w705503.le
    rw [w444176.w057680 K 4] at h₁
    simp only [div_eq_mul_inv] at h₁ h₂ ⊢
    linarith only [h₁,h₂, mul_pos (hN.w978070 5) hN.w705503]
  have t₁ := w683092.w210938 A u _ (V.w130487 ⟨z, s, 0, b⟩) ((f 0).step c)
    (V.w130487 ⟨0, s, 0, b - g⟩) hφ
  have t₂ := w683092.w210938 A u _ ((f 0).step c)
    ((f s₀).step ((c : ℝ) - ⌈g * K.w338779⌉₊ * K.k)) (V.w130487 ⟨0, s, 0, b - g⟩) hφ
  have l₁ := (w683092.w574378 A u _ (V.w130487 ⟨z, s, 0, b⟩) ((f 0).step c)
      hφ).2
  have l₂ := (w683092.w574378 A u _ ((f s₀).step ((c : ℝ) - ⌈g * K.w338779⌉₊ *
      K.k))
    (V.w130487 ⟨0, s, 0, b - g⟩) hφ).2
  linarith


end ErdosWoods.Three.Refine
