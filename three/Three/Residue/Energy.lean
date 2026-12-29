import Three.Residue.Harness
import Three.Residue.Reduction
import P.M98521

/-!
# An energy decrement for the first tower

Adapted from the fixed-prime and rational-box argument in
Project 11 (P.M46881). The logarithmic error and bad-prime
counts need only λ⁴ ≤ J. We evaluate the interpolation charge
as λ³ pulse³ times the mesh factor, allowing a larger interpolation order while using
the joint potential to bound the cost of the iteration.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators
open w439130.E.w999802
open private w439130.E.w999802.w282232.w960837 from P.M46881
open private w439130.E.w999802.w282232.w303328 from P.M46881
open private w439130.E.w999802.w282232.v259673 from P.M46881
open private w439130.E.w999802.w282232.w068215 from P.M46881
open private w439130.E.w999802.w282232.w786293 from P.M46881
open private w439130.E.w999802.w282232.w880528 from P.M46881
open private w439130.E.w999802.w282232.w444893 from P.M46881
open private w439130.E.w999802.w282232.w559988 from P.M46881
open private w439130.E.w999802.w282232.w275205 from P.M46881
open private w439130.E.w999802.w282232.v630472 from P.M46881
open private w439130.E.w999802.w282232.w871998 from P.M46881
open private w439130.E.w999802.w282232.w134043 from P.M46881

/-- The seed and every subsequent interpolation have range O(λ·pulse).
The logarithm of the coefficient height contributes one further pulse. -/
private theorem energy_fee {t l k R₀ X B : ℝ} (hB : 0 < B)
    (t0 : 0 < t) (hl : 0 < l)
    (w450000 : 0 ≤ k) (hk : k ≤ 101/100 * l * B) (w669257 : 0 ≤ R₀) (hR : R₀ ≤ 21 * l * t)
    (hX : Real.log X ≤ 11 * (t/42)) :
    2000 * (k * R₀) ^ 2 * Real.log X ≤ k * (l ^ 3 * (250000 * t^3) * B) := by
  calc
    _ ≤ 2000 * (k * R₀) ^ 2 * (11 * (t/42)) := mul_le_mul_of_nonneg_left hX (by positivity)
    _ = k * (22000 * (k * R₀ ^ 2 * (t/42))) := by ring
    _ ≤ k * (22000 * ((101/100 * l * B) * (21 * l * t) ^ 2 * (t/42))) := by gcongr
    _ ≤ _ := by
      linarith only [mul_nonneg w450000 (show 0 ≤ l^3 * t^3 * B by positivity)]

private theorem w216896 {t l J H k R₀ : ℝ} (w344057 : 108 * t ^ 16 ≤ t^17) (w568345 : 10 ^ 6 ≤ l)
    (w446294 : l^2 * t^17 ≤ J) (hH : H ≤ 9 * J ^ 10) (w450000 : 0 ≤ k) (hk : k ≤ 2 * l * t ^ 14) (w669257 : 0 ≤ R₀) (hR : R₀ ≤ 3 * l * t ^ 2) :
    2 * H * (k * R₀) ≤ J ^ 11 := by
  have w702372 : 0 ≤ l := by linarith
  calc
    _ ≤ 2 * (9 * J ^ 10) * ((2 * l * t ^ 14) * (3 * l * t ^ 2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hH (by norm_num))
        (mul_le_mul hk hR w669257 (w450000.trans hk)) (mul_nonneg w450000 w669257) (by positivity)
    _ = J ^ 10 * (l ^ 2 * (108 * t ^ 16)) := by ring
    _ ≤ J ^ 10 * (l ^ 2 * t^17) := by gcongr
    _ ≤ J ^ 10 * J := by gcongr
    _ = J ^ 11 := by ring

private theorem w690882 {t l J N : ℝ} (w344057 : t ≤ l) (w568345 : 10 ^ 6 ≤ l) (w446294 : l ^ 2 ≤ J) (w479897 : Real.log J ≤ t)
    (hN : J ^ 9 ≤ N) : 2 * Real.log (J ^ 11) ≤ l⁻¹ ^ 7 * N := by
  have w702372 : 0 < l := by linarith
  have w585370 : 1 ≤ J := (one_le_pow₀ (by linarith)).trans w446294
  rw [Real.log_pow, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  have w463900 : Real.log J ≤ l := w479897.trans w344057
  calc 2 * ((11 : ℕ) * Real.log J) * l ^ 7 ≤ 22 * l * l ^ 7 := by
        push_cast
        have := mul_le_mul_of_nonneg_right w463900 (pow_nonneg w702372.le 7)
        linarith
    _ ≤ l * l * l ^ 7 := by gcongr; linarith
    _ = l ^ 9 := by ring
    _ ≤ J ^ 9 := pow_le_pow_left₀ w702372.le ((le_self_pow₀ (by linarith) (by decide)).trans w446294) _
    _ ≤ N := hN

set_option maxHeartbeats 3800000 in
theorem Window.improve [v080436] [TowerRow] {s : Sc} (hs : Window s)
    {A : v746865} {d : v622112 A} (hA : d.w339979 2000)
    {𝒮 : w181769.w889322 A 2 10 s} (T : Towers 𝒮) {c : v887503 2 (w439130.E.w999802.size 2 s)} {I : Finset v642603} {u : A.M.F}
    {uo : ∀ p, (𝒮 p).W.M.F} {R ς δ a : ℝ} : Tally d T c I u uo R ς δ a →
    R ≤ s.lam * (20 * pulse s) + s.lam → a ≤ 7 → w225675 u ≤ 1 / 14 * s.lam * amplitude s → c.name 2 ∉ I → ∀ i : Fin 2,
  ∃ (Ψ : ℝ) (u' : A.M.F) (w115439 : ∀ p, (𝒮 p).W.M.F),
    Tally d T c (insert (c.name 2) I) u' w115439 (R + 4) (ς + 2 * s.w109547 3) (δ + 2/rim s) (a + 340/(mesh s)^2) ∧
    w225675 u' ^ 2 ≤ w225675 u ^ 2 - Ψ + depth s ^ 2 / 2 ∧
    w953472 (ς + 2 * s.w109547 3) fun p => dist ((c.box i).g p.1 • uo p) (uo p) ≤ 3 * √Ψ + depth s / 100 + 5 := by
  intro st hR ha hu hn i
  let e := depth s
  classical
  have w085638 : w462640 := w907149
  have w240261 := hs.step_size
  have w673434 : (10:ℝ)^6 ≤ pulse s := le_trans (by norm_num) hs.pulse_big
  have w344057 := hs.pulse_room (show 32 ≤ 40 by decide)
  have w446294 := hs.power (show 2 ≤ 2 by decide)
  have w479897 := hs.pulse_log
  have t1 : (1 : ℝ) ≤ pulse s := le_trans (by norm_num) w673434
  have w954714 : pulse s ^ 6 ≤ s.lam := (pow_le_pow_right₀ t1 (by norm_num)).trans w344057
  have w562294 : pulse s ≤ s.lam := (le_self_pow₀ t1 (by norm_num)).trans w344057
  have w786489 : pulse s ^ 2 ≤ s.lam := (pow_le_pow_right₀ t1 (by norm_num)).trans w954714
  have t11 : 11 * pulse s ≤ s.lam := by nlinarith only [w786489, w673434, t1]
  have w568345 : (10 : ℝ) ^ 6 ≤ s.lam := w673434.trans w562294
  have w702372 : 0 < s.lam := by linarith only [w568345]
  have l1 : (1 : ℝ) ≤ s.lam := by linarith only [w568345]
  have w153494 := w446294
  have w585370 : (1 : ℝ) ≤ s.J := (one_le_pow₀ l1).trans w153494
  have w424531 : s.lam ≤ s.J := (le_self_pow₀ l1 (by norm_num)).trans w153494
  have hJ2 : 2 * s.lam ≤ s.J := by simpa using hs.gap hs.ord (show 1 < 3 by decide)
  have w236583 : s.J ≤ s.J ^ 10 := le_self_pow₀ w585370 (by norm_num)
  have w669257 : 0 ≤ R := v155653.IsRat.w046131 st.rat
  obtain ⟨M,hM,hMa,T₀,selected,stable,bill⟩ := st.small
  obtain ⟨w,w745500,w848202,hw,w598256,w352493,avg⟩ := hs.bootstrap st ha bill
  let B := d.D w
  have hB : B ≤ s.J ^ 2 := hw.trans hs.credit_quad
  have w125640 : d.D w ≤ B := le_rfl
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℕ, R₀ = ⌊R + 2⌋₊ := ⟨_, rfl⟩
  have w422126 : w904492.w327685 w R₀ := hR₀ ▸ w439130.E.w999802.w282232.w303328 (by linarith only [w669257]) w848202
  have w314851 : (R₀ : ℝ) ≤ R + 2 := hR₀ ▸ Nat.floor_le (by linarith only [w669257])
  set g := (c.box i).g
  have w501155 : ∀ t, w904492.w327685 (g t • w) R₀ := fun t =>
    w438137.1 ((w840213 (g t) (δ := 1)).2 (w438137.2 w422126))
  set k := ⌈s.lam * order s⌉₊ with hk
  set m' := ⌈8 * s.J ^ 10 / k⌉₊ with hm'
  have hlk' : s.lam * order s ≤ k := Nat.le_ceil _
  have w794563 : (100:ℝ) ≤ k := hs.probe_big.trans hlk'
  have hm := hs.mesh_pos
  have ho := hs.order_pos
  have hmul : 1 ≤ s.lam * order s := le_trans (by norm_num) hs.probe_big
  have hko : (k : ℝ) ≤ 2 * s.lam * order s :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ s.lam * order s)).le.trans (by linarith only [hmul])
  have hko1 : (k : ℝ) ≤ 101 / 100 * s.lam * order s :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ s.lam * order s)).le.trans (by linarith only [hs.probe_big])
  have hku : (k : ℝ) ≤ 2 * s.lam * mesh s :=
    hko.trans (mul_le_mul_of_nonneg_left hs.order_le (by positivity))
  have hkMesh : (k : ℝ) ≤ 2 * s.lam * v594492 s ^ 14 :=
    hko.trans (mul_le_mul_of_nonneg_left (hs.order_small.trans (one_le_pow₀ hs.one)) (by positivity))
  have hkj : (k : ℝ) ≤ s.J := hku.trans (by
    refine le_trans (mul_le_mul_of_nonneg_left hs.mesh_bound (by positivity)) ?_
    rw [mul_assoc,←sq]
    exact hs.gap hs.ord (by decide))
  have w450000 : 0 < k := by exact_mod_cast (show (0:ℝ) < k by linarith only [w794563])
  have w815056 : 8 * s.J ^ 10 ≤ (k : ℝ) * m' := by
    have := Nat.le_ceil (8 * s.J ^ 10 / k)
    rw [div_le_iff₀ (by positivity)] at this
    linarith only [this]
  have w457787 : (k : ℝ) * m' ≤ 9 * s.J ^ 10 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 8 * s.J ^ 10 / k by positivity)
    rw [← hm'] at this
    have h1 : (k : ℝ) * m' ≤ k * (8 * s.J ^ 10 / k + 1) := by gcongr
    rw [mul_add, mul_div_cancel₀ _ (by positivity), mul_one] at h1
    have : (k : ℝ) ≤ s.J ^ 10 := hkj.trans w236583
    linarith only [h1, this]
  have m0 : 0 < m' := by
    rcases Nat.eq_zero_or_pos m' with h | h
    · rw [h] at w815056
      push_cast at w815056
      linarith only [w815056, pow_pos (by linarith only [w585370] : (0 : ℝ) < s.J) 10]
    · exact h
  obtain ⟨v, E, w573381, w109029, w081051, w120792, w354342⟩ := w085638 (K := ℚ) (M := A.M) (k := k) (m' := m') (R := R₀)
    (fun t => g t • w) (r := w225675 w) w450000 m0 w501155 (fun t => w439130.E.w999802.w282232.w960837 _ _)
  have w296646 : Function.Injective v := fun a b h => by
    by_contra hab
    exact E.w560302 hab (by simp [w109029, w837720, h])
  have w158186 : 1 ≤ k * m' := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero w450000.ne' m0.ne')
  set Z := w439130.E.w999802.w282232.w444893 E v (k * m') w109029 (fun a => by rw [w081051]; exact w745500.v481252 _) (fun a => (w573381 a).2) w158186 with w508491
  have w479898 : Z.w932892 (v385319 (0, 1)) := ⟨by simp [v385319], fun a => by
    have := (w573381 a).1
    simp [Z, w439130.E.w999802.w282232.w444893, w904492.v999155.v957874, w109029, w837720, v385319]
    omega⟩
  have w682158 : 2 ≤ s.lam * pulse s ^ 2 :=
    le_trans (by linarith only [w568345]) (le_mul_of_one_le_right w702372.le (one_le_pow₀ t1))
  have wR_seed : (R₀ : ℝ) ≤ 21 * s.lam * pulse s := by
    linarith only [w314851, hR, w568345, mul_le_mul_of_nonneg_left w673434 w702372.le]
  have w870891 : (R₀ : ℝ) ≤ 3 * s.lam * pulse s ^ 2 := by
    nlinarith only [wR_seed, mul_le_mul_of_nonneg_left w673434
      (mul_pos w702372 hs.pulse_pos).le, mul_pos w702372 hs.pulse_pos]
  have hH : (Z.H : ℝ) ≤ 9 * s.J ^ 10 := by
    show (((k * m' : ℕ)) : ℝ) ≤ _
    push_cast
    exact w457787
  have ht := hs.pos
  have hR0' : (R₀ : ℝ) ≤ 3 * s.lam * v594492 s ^ 2 :=
    w870891.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.pulse_pos.le hs.pulse_le _) (by positivity))
  have h108 : 108 * v594492 s^16 ≤ v594492 s^17 := by
    refine (mul_le_mul_of_nonneg_right (by linarith only [hs.big] : 108 ≤ v594492 s) (pow_nonneg ht.le _)).trans ?_
    rw [←pow_succ']
  have hX := w216896 h108 w568345 hs.parent hH (Nat.cast_nonneg _) hkMesh (Nat.cast_nonneg _) hR0'
  have tight : Real.log s.J ≤ pulse s / 42 := by unfold pulse cycles; linarith
  have w764872 := w439130.E.w999802.w282232.w871998 (by positivity) hX w585370 tight
  have hL : (2000:ℝ) * ((k : ℝ) * R₀) ^ 2 * Real.log (2 * Z.H * (k * R₀)) ≤ k * energyFee s :=
    energy_fee ho hs.pulse_pos hs.positive (Nat.cast_nonneg _) hko1 (Nat.cast_nonneg _) wR_seed w764872
  have w480155 : (Z.w492462 : ℝ) = k * R₀ := by simp [w904492.v999155.w492462, Z, w439130.E.w999802.w282232.w444893, w120792]
  obtain ⟨w617307, mean'⟩ := w439130.E.w999802.w282232.w559988 hA w450000 Z w479898 (fun a => w120792 a) (B := B) (L := energyFee s) (μ := w.v463997)
    (fun a => by show d.D (E.z a) ≤ B; rw [w081051]; exact (d.w316874 _ w745500).trans_le w125640)
    (fun a => by show (E.z a).v463997 = w.v463997; rw [w081051]; exact (w099116 _ _).2) (by linarith only [w352493]) hL

  set y := (k : ℝ≥0)⁻¹ • Z.v892529 (v385319 (0, 1)) with hy
  have w181890 : 16 * (Z.w492462 : ℝ) ≤ s.lam ^ 3 := by
    rw [w480155]
    calc 16 * ((k:ℝ) * R₀) ≤ 16 * ((2 * s.lam * v594492 s ^ 14) * (3 * s.lam * v594492 s ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hkMesh hR0' (Nat.cast_nonneg _) (by positivity)) (by norm_num)
      _ = (96 * v594492 s ^ 16) * s.lam ^ 2 := by ring
      _ ≤ s.lam * s.lam ^ 2 := mul_le_mul_of_nonneg_right
        (hs.absorb (by linarith only [hs.big]) (by decide)) (sq_nonneg _)
      _ = s.lam ^ 3 := by ring
  have w700731 : Real.log (2 * Z.H * Z.w492462) ≤ s.lam := by
    rw [w480155]
    linarith only [w764872,t11,t1]
  have w881833 : ∑ a, d.D (Z.z a) ≤ s.J ^ 3 := by
    have hle : ∀ a, d.D (Z.z a) ≤ B := fun a => by
      show d.D (E.z a) ≤ B; rw [w081051]; exact (d.w316874 _ w745500).trans_le w125640
    have := Finset.sum_le_card_nsmul Finset.univ (fun a => d.D (Z.z a)) B fun a _ => hle a
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    calc ∑ a, d.D (Z.z a) ≤ k * B := this
      _ ≤ s.J * s.J^2 := mul_le_mul hkj hB (d.w285291 w745500) (by positivity)
      _ = s.J ^ 3 := by ring
  have w423081 := hs.reduction hA Z w181890 w700731 w881833
  have w683593 := hs.primes (C₀ := 10) le_rfl
  have w087302 : ∀ a, (v a : ℝ) ≤ s.J ^ 11 := fun a => by
    have : (v a : ℝ) ≤ k * m' := by exact_mod_cast (w573381 a).2
    calc (v a : ℝ) ≤ 9 * s.J ^ 10 := this.trans w457787
      _ ≤ s.J * s.J ^ 10 := by gcongr; linarith only [hJ2, w568345]
      _ = s.J ^ 11 := by ring
  have w685533 : 2 * Real.log (s.J ^ 11) ≤ s.w109547 7 * w716020 10 s.J :=
    w690882 w562294 w568345 w153494 w479897 w683593
  have w605118 := w439130.E.w999802.w282232.w275205 (C₀ := 10) (J := s.J) w296646 (fun a => (w573381 a).1) w087302 w685533
    (by unfold Sc.w109547; exact pow_nonneg (inv_nonneg.2 w702372.le) _)
  have good := (selected.v873474 w423081).v873474 w605118
  have hε : ς + s.w109547 4 + (k * k + k) * s.w109547 7 ≤ ς + 2 * s.w109547 3 := by
    have h1 : (k:ℝ) * k ≤ 4 * s.lam^3 := by
      calc
        _ ≤ (2 * s.lam * mesh s) * (2 * s.lam * mesh s) := by gcongr
        _ = 4 * s.lam ^ 2 * (mesh s)^2 := by ring
        _ ≤ 4 * s.lam ^ 2 * s.lam := by gcongr; exact hs.mesh_small
        _ = _ := by ring
    have h2 : (k:ℝ) ≤ 2 * s.lam^2 := by
      refine hku.trans ?_
      rw [mul_assoc,sq]
      gcongr; exact hs.mesh_bound
    have h3 : (k:ℝ) * k + k ≤ s.lam^4 := by
      have h4 := pow_le_pow_right₀ l1 (show 2 ≤ 3 by decide)
      have h5 : 6 * s.lam^3 ≤ s.lam^4 := by
        rw [show s.lam^4 = s.lam*s.lam^3 by ring]
        gcongr; linarith only [w568345]
      linarith only [h1,h2,h4,h5]
    unfold Sc.w109547
    simp only [inv_pow]
    field_simp
    linarith only [h3,pow_le_pow_right₀ l1 (show 3 ≤ 4 by decide)]
  set Q : w353565 10 s.J → Prop := fun p => ((∀ a b, a ≠ b → ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b) ∧
    ∀ a, ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ)) ∧ w652623 (T.low p) c I (M * δ) (M • uo p) with hQ
  set w115439 : ∀ p, (𝒮 p).W.M.F := fun p => if Q p then
    (k : ℝ≥0)⁻¹ • w512847 (p.1 : ℕ) (fun a => (v a : ℤ)) (fun a => g (v a) • uo p) 0 else 0 with w427218

  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ, Ψ = 𝔼 t : Fin (k * m'),
      dist (g ((t : ℕ) + 1) • w) ((k : ℝ≥0)⁻¹ • E.v565840.v892529 ((((t : ℕ) + 1 : ℕ) : ℚ), 1)) ^ 2 := ⟨_, rfl⟩
  have w100907 : Ψ ≤ w225675 w ^ 2 - w225675 ((k : ℝ≥0)⁻¹ • E.v565840.v892529 (0, 1)) ^ 2 + 4 * w225675 w ^ 2 / k := by
    rw [hΨ]; exact w354342
  have hm1 : k * m' = (k * m' - 1) + 1 := by omega
  have w962925 : s.w109547 3 ≤ 1 / 2 := by
    unfold Sc.w109547
    rw [inv_pow, inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num
    linarith only [le_self_pow₀ l1 (show 3 ≠ 0 by norm_num), w568345]
  have w828569 : 0 ≤ s.w109547 3 := by unfold Sc.w109547; exact pow_nonneg (inv_nonneg.2 w702372.le) _
  have w786746 : ((k : ℝ≥0)⁻¹ : ℝ) ≤ 1 := by
    push_cast
    exact inv_le_one_of_one_le₀ (by exact_mod_cast w450000)
  have w456038 : (1 : ℝ) ≤ k := by exact_mod_cast w450000
  have w616971 : ∀ p : w353565 10 s.J, (p ∈ T₀ ∧
      (∀ E' : w904492.v999155 (A.res p.1).M k, Z.w540751 p.1 E' → ∀ x : ℤ × ℤ, E'.w932892 (x.1, x.2) →
        dist (A.w420401 p.1 (Z.v892529 (v385319 x))) (E'.v892529 (x.1, x.2)) ≤ s.w109547 3)) ∧
      ((∀ a b, a ≠ b → ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b) ∧ ∀ a, ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ)) →
      Q p ∧ dist (A.w420401 p.1 y.w219048) ((𝒮 p).v133105 (w115439 p).w219048) ≤
          dist (A.w420401 p.1 w) ((𝒮 p).v133105 (uo p)) + 1/mesh s ∧
        dist (g p.1 • uo p) (uo p) ≤ 3 * √Ψ + e / 100 + 5 := by
    rintro p ⟨⟨hp, hf⟩, hnd⟩
    have hd := hs.close_site st.rat.fin bill (by linarith only [ha]) p hp
    have hab := stable p hp
    have hq : Q p := ⟨hnd, hab⟩
    set P := p.1 with hP
    have hc : Function.Injective fun a => ((v a : ℤ) : AlgebraicClosure (ZMod P)) :=
      w439130.E.w999802.w282232.w068215 (P : ℕ) hnd.1
    have h0 : ∀ a, ((v a : ℤ) : AlgebraicClosure (ZMod P)) ≠ 0 := fun a h =>
      hnd.2 a ((CharP.intCast_eq_zero_iff _ (P : ℕ) _).1 h)
    set E' := w439130.E.w999802.w282232.v259673 (M := (A.res P).M) v hc (fun a => A.w420401 P (E.z a)) E.R
      (fun a => v746865.w267651 _ (E.int a)) with w745764
    have w418967 : Z.w540751 P E' := ⟨fun _ => rfl, fun _ => rfl, rfl⟩
    have w413722 : dist (A.w420401 P w) ((𝒮 p).v133105 (uo p)) ≤ 2 + e / 200 :=
      (dist_triangle _ (A.w420401 P u) _).trans (add_le_add ((w586893 P w u).trans (by linarith only [w598256])) hd)
    have e0 : 0 ≤ e := by linarith only [hd,dist_nonneg (x := A.w420401 P u) (y := (𝒮 p).v133105 (uo p))]
    refine ⟨hq, ?_, ?_⟩
    · let err := dist (A.w420401 P w) ((𝒮 p).v133105 (uo p))
      have w338928 : E'.w932892 (((0 : ℤ) : AlgebraicClosure (ZMod P)), ((1 : ℤ) : AlgebraicClosure (ZMod P))) :=
        w439130.E.w999802.w282232.w786293 _ _ _ _ _ fun a => by simpa using h0 a
      have f1 := hf E' w418967 (0, 1) w338928
      have f2 := w439130.E.w999802.w282232.w880528 (𝒮 p) hc (fun a => A.w420401 P (E.z a)) E.R
        (fun a => v746865.w267651 _ (E.int a)) h0 (fun a => g (v a) • uo p)
      have w207706 : ∑ a, dist (A.w420401 P (E.z a)) ((𝒮 p).v133105 (g (v a) • uo p)) ≤ k * err := by
        have := Finset.sum_le_card_nsmul Finset.univ
          (fun a => dist (A.w420401 P (E.z a)) ((𝒮 p).v133105 (g (v a) • uo p))) err fun a _ => by
          rw [w081051, w484024, w379801.w787094, _root_.dist_smul]
        rwa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      have e2 : dist (A.w420401 P y) ((𝒮 p).v133105 (w115439 p)) ≤ s.w109547 3 + err := by
        simp only [w427218, hq, ↓reduceIte]
        rw [w379801.w460046, hy, v746865.w817772, w903466.v039638]
        have := (dist_triangle _ _ _).trans (add_le_add f1 (f2.trans w207706))
        rw [NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ (by linarith only [w456038])]
        linarith only [this, mul_nonneg (sub_nonneg.2 w456038) w828569]
      have he : s.w109547 3 ≤ 1/mesh s := by
        rw [Sc.w109547,inv_pow,← one_div]
        exact one_div_le_one_div_of_le hs.mesh_pos
          (hs.mesh_bound.trans (le_self_pow₀ l1 (by decide)))
      exact (center_dist 𝒮 p y _).trans (e2.trans (by rw [add_comm]; exact add_le_add le_rfl he))
    · have w376869 : 8 * k ≤ (P : ℕ) := by
        have : (8 * k : ℝ) ≤ (P : ℕ) := by
          calc (8 * k : ℝ) ≤ 8 * s.J := by linarith only [hkj]
            _ ≤ s.J * s.J := by gcongr; linarith only [hJ2, w568345]
            _ = s.J ^ 2 := by ring
            _ ≤ s.J ^ 10 := pow_le_pow_right₀ w585370 (by norm_num)
            _ ≤ _ := p.2.1
        exact_mod_cast this
      have h4 : 4 * (P : ℕ) ≤ (k * m' - 1) + 1 := by
        rw [← hm1]
        have : (4 * (P : ℕ) : ℝ) ≤ k * m' := by linarith only [p.2.2, w815056]
        exact_mod_cast this
      have hξ : ∀ x : ℕ, (∀ a, (x : w637941 P) ≠ ((v a : ℕ) : w637941 P)) →
          dist (A.w420401 P ((k : ℝ≥0)⁻¹ • E.v565840.v892529 ((x : ℚ), 1))) ((k : ℝ≥0)⁻¹ • E'.v565840.v892529 ((x : w637941 P), 1)) ≤
            s.w109547 3 := fun x hx => by
        have w087411 : E.w932892 ((x : ℚ), 1) := ⟨by simp, fun a h => hx a (by
          rw [w904492.v999155.v957874, w109029] at h
          simp [w837720] at h
          have : x = v a := by exact_mod_cast (sub_eq_zero.1 (by linarith only [h] : (x : ℚ) - v a = 0))
          rw [this])⟩
        have w461796 : E'.w932892 ((((x : ℤ)) : AlgebraicClosure (ZMod P)), ((1 : ℤ) : AlgebraicClosure (ZMod P))) :=
          w439130.E.w999802.w282232.w786293 _ _ _ _ _ fun a h => hx a (by
            push_cast at h
            exact sub_eq_zero.1 h)
        have f := hf E' w418967 ((x : ℤ), 1) w461796
        have w895333 := w461796
        rw [Int.cast_natCast, Int.cast_one] at w895333
        simp only [v385319, Int.cast_natCast, Int.cast_one] at f
        rw [E.w775319 w087411, E'.w775319 w895333, v746865.w817772, w903466.v039638]
        exact (mul_le_of_le_one_left dist_nonneg w786746).trans f
      have mv := v155653.w245455 P (m := k * m' - 1) w376869 h4 (g := g) (c.box i).g_add w
        (fun x : ℚ => (k : ℝ≥0)⁻¹ • E.v565840.v892529 (x, 1)) (fun x => (k : ℝ≥0)⁻¹ • E'.v565840.v892529 (x, 1))
        (fun a => ((v a : ℕ) : w637941 P)) hξ
      have w381964 := w439130.E.w999802.w282232.v630472 hm1.symm
        (fun t : ℕ => dist (g (t + 1) • w) ((k : ℝ≥0)⁻¹ • E.v565840.v892529 (((t + 1 : ℕ) : ℚ), 1)) ^ 2)
      have w998745 : dist (g P • A.w420401 P w) (A.w420401 P w) ≤ 3 * √Ψ + 2 * s.w109547 3 := by
        rw [hΨ, ← w381964]
        exact mv
      rw [← w379801.w739804 (𝒮 p), w379801.w787094]
      have t1 : dist (g P • (𝒮 p).v133105 (uo p)) (g P • A.w420401 P w) ≤ 2 + e / 200 := by
        rw [_root_.dist_smul, dist_comm]
        exact w413722
      linarith only [dist_triangle4 (g P • (𝒮 p).v133105 (uo p)) (g P • A.w420401 P w) (A.w420401 P w) ((𝒮 p).v133105 (uo p)),
        dist_comm (A.w420401 P w) ((𝒮 p).v133105 (uo p)), t1, w998745, w413722, w962925]
  set I' := insert (c.name 2) I with hI'
  have sub : I ⊆ I' := Finset.subset_insert _ _
  have : ∀ j, NeZero (w439130.E.w999802.size 2 s j) := fun j => ⟨by simp [w439130.E.w999802.size, Sc.v115716]⟩
  have w425939 : ∀ j < 2, ((w439130.E.w999802.size 2 s (j + 1) : ℕ) : ℝ) * s.J ^ 45 ≤ (w439130.E.w999802.size 2 s j : ℕ) := fun j hj => by
    have e : 3 * 2 + 51 - j = (3 * 2 + 51 - (j + 1)) + 1 := by omega
    simp only [w439130.E.w999802.size]
    rw [e]
    have := w240261 (3 * 2 + 51 - (j + 1))
    have : (0 : ℝ) ≤ (s.v115716 2 10 (3 * 2 + 51 - (j + 1)) : ℝ) * s.J ^ 45 := by positivity
    linarith
  have w423175 : ∀ j, 2 ≤ w439130.E.w999802.size 2 s j := fun j => by simp [w439130.E.w999802.size, Sc.v115716]
  have hmem : ∀ j ≤ 2, c.name j ∈ I' := fun j hj => by
    rcases hj.lt_or_eq with hj | rfl
    · exact Finset.mem_insert_of_mem (st.mem j hj)
    · exact Finset.mem_insert_self _ _
  have h6 : 6 ≤ k := by exact_mod_cast (show (6 : ℝ) ≤ k by linarith only [w794563, w568345])

  have w253514 : ∀ a, (v a : ℝ) ≤ s.J ^ 40 := fun a => (w087302 a).trans (pow_le_pow_right₀ w585370 (by norm_num))
  obtain ⟨stepLo,stepHi⟩ := hs.after_cost hM ha hMa hlk'
  have Mhi : M ≤ 2 := by
    exact_mod_cast (show (M:ℝ) ≤ 2 by linarith only [hMa,ha])
  have w914168 : ∀ p, Q p → v050344 (w886509 I') (w115439 p) ∧ w652623 (T.low p) c I' ((after k M:ℝ) * (δ + 2/rim s)) (after k M • w115439 p) := fun p hq => by
    simp only [w427218, hq, ↓reduceIte]
    have num := hs.numeric p
    have hinj : Function.Injective fun a => ((v a : ℕ) : ZMod (p.1 : ℕ)) := fun a b h =>
      w439130.E.w999802.w282232.w068215 (K := ZMod (p.1 : ℕ)) (p.1 : ℕ) hq.1.1 (by simpa using h)
    exact move (T.low p) c i v hs.rim_pos hs.rim_slack num.1 num.2.1 w425939 w423175 hmem
      ((st.fix p).mono (w114564.w945478 sub)) hM Mhi
      (fun E hE hind => hq.2 E hE (hind.mono (fun _ _ h => h) (w114564.w945478 sub))) h6 w253514 hinj
      (fun a h => hq.1.2 a ((CharP.intCast_eq_zero_iff (ZMod (p.1:ℕ)) (p.1 : ℕ) _).1 (by simpa using h)))
  have hnorm : w225675 y.w219048 ^ 2 ≤ w225675 u ^ 2 - Ψ + depth s ^ 2 / 2 := by
    have hy0 : w225675 y.w219048 ^ 2 ≤ w225675 y ^ 2 := by
      rw [w560912.w643623 (w280452 A)]
      linarith only [sq_nonneg y.v463997]
    have w550909 : v385319 (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [v385319]
    have w716559 : y = (k : ℝ≥0)⁻¹ • E.v565840.v892529 (0, 1) := by
      rw [hy, w550909, E.w775319 (w550909 ▸ w479898)]
      rfl
    have hr : w225675 w ≤ w225675 u + 2 := by
      unfold w225675
      linarith only [dist_triangle w u 0, w598256]
    rw [← w716559] at w100907
    have hp : 1000 ≤ s.lam * amplitude s :=
      le_trans (by linarith only [w568345]) (le_mul_of_one_le_right w702372.le
        (by linarith only [hs.amplitude_big]))
    have hR2 : w225675 w ≤ 1/13 * s.lam * amplitude s := by linarith only [hr,hu,hp]
    have grow : w225675 w ^ 2 ≤ w225675 u ^ 2 + 4 * w225675 u + 4 := by
      linarith only [pow_le_pow_left₀ (w603083 w) hr 2]
    have small : 7 * s.lam * pulse s ^ 2 ≤ depth s ^ 2 / 4 := by
      unfold depth
      linarith only [mul_le_mul_of_nonneg_right hs.slender_room w702372.le,
        mul_nonneg w702372.le (sq_nonneg (pulse s))]
    have growCost : 4 * w225675 u + 4 ≤ 7 * s.lam * pulse s ^ 2 := by
      linarith only [hu,hp,mul_le_mul_of_nonneg_left hs.amplitude_le w702372.le, mul_le_mul_of_nonneg_left (le_self_pow₀ t1 (by decide : 2 ≠ 0)) w702372.le]
    have prod : depth s ^ 2 * mesh s ^ 2 = 1 * s.lam ^ 2 * amplitude s ^ 2 := by
      unfold mesh depth
      have hsp := hs.slender_pos
      field_simp
    have sampling : 4 * w225675 w ^ 2 / k ≤ depth s ^ 2 / 4 := by
      rw [div_le_iff₀ (by positivity : (0:ℝ) < k)]
      linarith only [pow_le_pow_left₀ (w603083 w) hR2 2,prod,
        mul_le_mul_of_nonneg_left (hs.probe.trans hlk') (sq_nonneg (depth s)),
        mul_nonneg (sq_nonneg s.lam) (sq_nonneg (amplitude s))]
    linarith only [w100907,hy0,sampling,small,grow,growCost]
  let uo' : ∀ p, (𝒮 p).W.M.F := fun p => (w115439 p).w219048
  let T' := T₀.filter fun p => Q p ∧
    dist (A.w420401 p.1 y.w219048) ((𝒮 p).v133105 (uo' p)) ≤
      dist (A.w420401 p.1 w) ((𝒮 p).v133105 (uo p)) + 1/mesh s
  have hb' := avg y.w219048 uo' T' (Finset.filter_subset _ _)
    (fun p hp => (Finset.mem_filter.mp hp).2.2) w617307.ht
  have hu' := hs.bill_bound hb' (hs.cost_sum ha)
  refine ⟨Ψ, y.w219048, uo', ⟨⟨w617307.fin,w617307.mean,
      (w617307.mono (show _ ≤ R+4 by linarith only [w314851]) le_rfl).range,hu'⟩,
    fun j hj => Finset.mem_insert_of_mem (st.mem j hj), fun p => ?_,
    fun p => w560912.w432460 (L := (𝒮 p).W.M.Sub Unit) (𝒮 p).W.mass _,
    ⟨after k M,stepLo,stepHi,T',good.mono hε fun p hp => Finset.mem_filter.mpr
      ⟨hp.1.1, (w616971 p hp).1, (w616971 p hp).2.1⟩,
      fun p hp => center_scaled T p stepLo (w914168 p (Finset.mem_filter.mp hp).2.1).2,hb'⟩⟩, hnorm,
      good.mono hε fun p hp => (w616971 p hp).2.2⟩
  apply center_action 𝒮 p
  by_cases hq : Q p
  · exact (w914168 p hq).1
  · simp only [w427218, hq, ↓reduceIte]
    exact fun h _ => w834850 h

end ErdosWoods.Three.Residue
