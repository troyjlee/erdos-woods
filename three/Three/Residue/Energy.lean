import Three.Residue.Amplification
import Three.Residue.Reduction
import P.M98521

/-!
# An energy decrement for the first tower

Adapted from the fixed-prime and rational-box argument in
Project 11 (P.M46881). The logarithmic error and bad-prime
counts need only λ⁴ ≤ J. We evaluate the interpolation charge
as λ³t⁶ instead of replacing the last t power by λ.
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
open private w439130.E.w999802.w282232.w685912 from P.M46881

def energyFee [v080436] (s : Sc) : ℝ := s.lam ^ 3 * v594492 s ^ 6

private theorem energy_fee {C t l k R₀ X : ℝ} (C0 : 0 ≤ C) (hC : 198 * C ≤ t)
    (t1 : 1 ≤ t) (w344057 : t ^ 6 ≤ l)
    (w450000 : 0 ≤ k) (hk : k ≤ 2 * l) (w669257 : 0 ≤ R₀) (hR : R₀ ≤ 3 * l * t ^ 2)
    (hX : Real.log X ≤ 11 * t) :
    C * (k * R₀) ^ 2 * Real.log X ≤ k * (l ^ 3 * t ^ 6) := by
  have t0 : 0 ≤ t := by linarith
  have w702372 : 0 ≤ l := le_trans (by positivity) w344057
  calc
    _ ≤ C * (k * R₀) ^ 2 * (11 * t) := mul_le_mul_of_nonneg_left hX (by positivity)
    _ = k * (11 * C * (k * R₀ ^ 2 * t)) := by ring
    _ ≤ k * (11 * C * ((2 * l) * (3 * l * t ^ 2) ^ 2 * t)) := by
      gcongr
    _ = k * ((198 * C) * (l ^ 3 * t ^ 5)) := by ring
    _ ≤ k * (t * (l ^ 3 * t ^ 5)) := by gcongr
    _ = _ := by ring

private theorem w216896 {t l J H k R₀ : ℝ} (t1 : 1 ≤ t) (w344057 : t ^ 6 ≤ l) (w568345 : 10 ^ 6 ≤ l) (w446294 : l ^ 4 ≤ J)
    (hH : H ≤ 9 * J ^ 10) (w450000 : 0 ≤ k) (hk : k ≤ 2 * l) (w669257 : 0 ≤ R₀) (hR : R₀ ≤ 3 * l * t ^ 2) :
    2 * H * (k * R₀) ≤ J ^ 11 := by
  have t0 : 0 ≤ t := by linarith
  have w702372 : 0 ≤ l := by linarith
  have t2 : t ^ 2 ≤ l := le_trans (pow_le_pow_right₀ t1 (by norm_num)) w344057
  have w942730 : k * R₀ ≤ 6 * l ^ 3 := by
    calc k * R₀ ≤ (2 * l) * (3 * l * t ^ 2) := mul_le_mul hk hR w669257 (by positivity)
      _ = 6 * l ^ 2 * t ^ 2 := by ring
      _ ≤ 6 * l ^ 2 * l := by gcongr
      _ = 6 * l ^ 3 := by ring
  have w285968 : 108 * l ^ 3 ≤ J := by
    calc 108 * l ^ 3 ≤ l * l ^ 3 := by gcongr; linarith
      _ = l ^ 4 := by ring
      _ ≤ J := w446294
  calc 2 * H * (k * R₀) ≤ 2 * (9 * J ^ 10) * (6 * l ^ 3) := by gcongr
    _ = J ^ 10 * (108 * l ^ 3) := by ring
    _ ≤ J ^ 10 * J := by gcongr
    _ = J ^ 11 := by ring

private theorem w690882 {t l J N : ℝ} (w344057 : t ≤ l) (w568345 : 10 ^ 6 ≤ l) (w446294 : l ^ 4 ≤ J) (w479897 : Real.log J ≤ t)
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

set_option maxHeartbeats 2400000 in
theorem Window.improve [v080436] {s : Sc} (hs : Window s)
    {A : v746865} {d : v622112 A} (hA : d.w339979 2000)
    {𝒮 : w181769.w889322 A 2 10 s} (T : Towers 𝒮) {c : v887503 2 (w439130.E.w999802.size 2 s)} {I : Finset v642603} {u : A.M.F}
    {uo : ∀ p, (𝒮 p).W.M.F} {R B ς e δ : ℝ} : At d T c I u uo R B ς e δ →
    R ≤ 2 * s.lam * v594492 s ^ 2 → B ≤ s.J → w225675 u ≤ 3 / 2 * s.lam * v594492 s → c.name 2 ∉ I → ∀ i : Fin 2,
  ∃ (Ψ : ℝ) (u' : A.M.F) (w115439 : ∀ p, (𝒮 p).W.M.F),
    At d T c (insert (c.name 2) I) u' w115439 (R + 4) (B + energyFee s) (ς + 2 * s.w109547 3) (e + 5) (δ + 2) ∧
    w225675 u' ^ 2 ≤ w225675 u ^ 2 - Ψ + 23 * s.lam * v594492 s ^ 2 ∧
    w953472 (ς + 2 * s.w109547 3) fun p => dist ((c.box i).g p.1 • uo p) (uo p) ≤ 3 * √Ψ + 2 * e + 5 := by
  intro st hR hB hu hn i
  classical
  have w085638 : w462640 := w907149
  have w796676 : w548929 := w156080 (w047168 w919462 w856468 w203391) w374683
  have w240261 := hs.step_size
  have w673434 := hs.big
  have w344057 := hs.room (show 57 ≤ 159 by decide)
  have w446294 := hs.four
  have w479897 := hs.size.logJ
  have hC : 198 * (2000:ℝ) ≤ v594492 s := by linarith only [hs.big]
  have C0 : 0 ≤ (2000:ℝ) := hA.nonneg
  have t1 : (1 : ℝ) ≤ v594492 s := le_trans (by norm_num) w673434
  have w954714 : v594492 s ^ 6 ≤ s.lam := (pow_le_pow_right₀ t1 (by norm_num)).trans w344057
  have w562294 : v594492 s ≤ s.lam := (le_self_pow₀ t1 (by norm_num)).trans w344057
  have w786489 : v594492 s ^ 2 ≤ s.lam := (pow_le_pow_right₀ t1 (by norm_num)).trans w954714
  have t11 : 11 * v594492 s ≤ s.lam := by nlinarith only [w786489, w673434, t1]
  have w568345 : (10 : ℝ) ^ 6 ≤ s.lam := w673434.trans w562294
  have w702372 : 0 < s.lam := by linarith only [w568345]
  have l1 : (1 : ℝ) ≤ s.lam := by linarith only [w568345]
  have w153494 := w446294
  have w585370 : (1 : ℝ) ≤ s.J := (one_le_pow₀ l1).trans w153494
  have w424531 : s.lam ≤ s.J := (le_self_pow₀ l1 (by norm_num)).trans w153494
  have hJ2 : 2 * s.lam ≤ s.J := by
    have : 2 * s.lam ≤ s.lam ^ 4 := by
      calc 2 * s.lam ≤ s.lam * s.lam := by gcongr; linarith only [w568345]
        _ = s.lam ^ 2 := by ring
        _ ≤ s.lam ^ 4 := pow_le_pow_right₀ l1 (by norm_num)
    exact this.trans w153494
  have w236583 : s.J ≤ s.J ^ 10 := le_self_pow₀ w585370 (by norm_num)
  have w669257 : 0 ≤ R := v155653.IsRat.w046131 st.rat
  obtain ⟨w, w745500, w848202, w125640, w598256, w352493⟩ := st.rat.v189190 hA one_pos (R' := R + 2) (by linarith only [])
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℕ, R₀ = ⌊R + 2⌋₊ := ⟨_, rfl⟩
  have w422126 : w904492.w327685 w R₀ := hR₀ ▸ w439130.E.w999802.w282232.w303328 (by linarith only [w669257]) w848202
  have w314851 : (R₀ : ℝ) ≤ R + 2 := hR₀ ▸ Nat.floor_le (by linarith only [w669257])
  set g := (c.box i).g
  have w501155 : ∀ t, w904492.w327685 (g t • w) R₀ := fun t =>
    w438137.1 ((w840213 (g t) (δ := 1)).2 (w438137.2 w422126))
  set k := ⌈s.lam⌉₊ with hk
  set m' := ⌈8 * s.J ^ 10 / k⌉₊ with hm'
  have w794563 : s.lam ≤ k := Nat.le_ceil _
  have hku : (k : ℝ) ≤ 2 * s.lam := (Nat.ceil_lt_add_one w702372.le).le.trans (by linarith only [l1])
  have w450000 : 0 < k := by exact_mod_cast w702372.trans_le w794563
  have w815056 : 8 * s.J ^ 10 ≤ (k : ℝ) * m' := by
    have := Nat.le_ceil (8 * s.J ^ 10 / k)
    rw [div_le_iff₀ (by positivity)] at this
    linarith only [this]
  have w457787 : (k : ℝ) * m' ≤ 9 * s.J ^ 10 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 8 * s.J ^ 10 / k by positivity)
    rw [← hm'] at this
    have h1 : (k : ℝ) * m' ≤ k * (8 * s.J ^ 10 / k + 1) := by gcongr
    rw [mul_add, mul_div_cancel₀ _ (by positivity), mul_one] at h1
    have : (k : ℝ) ≤ s.J ^ 10 := hku.trans (hJ2.trans w236583)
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
  have w682158 : 2 ≤ s.lam * v594492 s ^ 2 :=
    le_trans (by linarith only [w568345]) (le_mul_of_one_le_right w702372.le (one_le_pow₀ t1))
  have w870891 : (R₀ : ℝ) ≤ 3 * s.lam * v594492 s ^ 2 := by linarith only [w314851, hR, w682158]
  have hH : (Z.H : ℝ) ≤ 9 * s.J ^ 10 := by
    show (((k * m' : ℕ)) : ℝ) ≤ _
    push_cast
    exact w457787
  have hX := w216896 t1 w954714 w568345 w153494 hH (Nat.cast_nonneg _) hku (Nat.cast_nonneg _) w870891
  have w764872 := w439130.E.w999802.w282232.w871998 (by positivity) hX w585370 w479897
  have hL : (2000:ℝ) * ((k : ℝ) * R₀) ^ 2 * Real.log (2 * Z.H * (k * R₀)) ≤ k * energyFee s :=
    energy_fee C0 hC t1 w954714 (Nat.cast_nonneg _) hku (Nat.cast_nonneg _) w870891 w764872
  have w480155 : (Z.w492462 : ℝ) = k * R₀ := by simp [w904492.v999155.w492462, Z, w439130.E.w999802.w282232.w444893, w120792]
  obtain ⟨w617307, mean'⟩ := w439130.E.w999802.w282232.w559988 hA w450000 Z w479898 (fun a => w120792 a) (B := B) (L := energyFee s) (μ := w.v463997)
    (fun a => by show d.D (E.z a) ≤ B; rw [w081051]; exact (d.w316874 _ w745500).trans_le w125640)
    (fun a => by show (E.z a).v463997 = w.v463997; rw [w081051]; exact (w099116 _ _).2) (by linarith only [w352493]) hL

  set y := (k : ℝ≥0)⁻¹ • Z.v892529 (v385319 (0, 1)) with hy
  have w181890 : (Z.w492462 : ℝ) ≤ s.lam ^ 3 := by
    rw [w480155]
    calc (k : ℝ) * R₀ ≤ (2 * s.lam) * (3 * s.lam * v594492 s ^ 2) :=
          mul_le_mul hku w870891 (Nat.cast_nonneg _) (by positivity)
      _ = 6 * s.lam ^ 2 * v594492 s ^ 2 := by ring
      _ = (6 * v594492 s ^ 2) * s.lam ^ 2 := by ring
      _ ≤ s.lam * s.lam ^ 2 := mul_le_mul_of_nonneg_right
        (hs.absorb (by linarith only [hs.big]) (by decide)) (sq_nonneg _)
      _ = s.lam ^ 3 := by ring
  have w700731 : Real.log (2 * Z.H * Z.w492462) ≤ s.lam ^ 5 := by
    rw [w480155]
    exact w764872.trans (t11.trans (le_self_pow₀ l1 (by norm_num)))
  have w881833 : ∑ a, d.D (Z.z a) ≤ s.J ^ 4 := by
    have hle : ∀ a, d.D (Z.z a) ≤ B := fun a => by
      show d.D (E.z a) ≤ B; rw [w081051]; exact (d.w316874 _ w745500).trans_le w125640
    have := Finset.sum_le_card_nsmul Finset.univ (fun a => d.D (Z.z a)) B fun a _ => hle a
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    calc ∑ a, d.D (Z.z a) ≤ k * B := this
      _ ≤ (2 * s.lam) * s.J := by
          rcases le_total 0 B with hB0 | hB0
          · exact mul_le_mul hku hB hB0 (by positivity)
          · have h1 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hB0
            have h2 : 0 ≤ 2 * s.lam * s.J := by positivity
            linarith only [h1, h2]
      _ ≤ s.J * s.J := by gcongr
      _ = s.J ^ 2 := by ring
      _ ≤ s.J ^ 4 := pow_le_pow_right₀ w585370 (by norm_num)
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
  have good := (st.good.v873474 w423081).v873474 w605118
  have hε : ς + s.w109547 5 + (k * k + k) * s.w109547 7 ≤ ς + 2 * s.w109547 3 := by
    have := w439130.E.w999802.w282232.w134043 w568345 (Nat.cast_nonneg k) hku
    unfold Sc.w109547
    linarith only [this]
  set Q : w353565 10 s.J → Prop := fun p => ((∀ a b, a ≠ b → ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b) ∧
    ∀ a, ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ)) ∧ w652623 (T.low p) c I δ (uo p) with hQ
  set w115439 : ∀ p, (𝒮 p).W.M.F := fun p => if Q p then
    (k : ℝ≥0)⁻¹ • w512847 (p.1 : ℕ) (fun a => (v a : ℤ)) (fun a => g (v a) • uo p) 0 else 0 with w427218

  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ, Ψ = 𝔼 t : Fin (k * m'),
      dist (g ((t : ℕ) + 1) • w) ((k : ℝ≥0)⁻¹ • E.v565840.v892529 ((((t : ℕ) + 1 : ℕ) : ℚ), 1)) ^ 2 := ⟨_, rfl⟩
  have w100907 : Ψ ≤ w225675 w ^ 2 - w225675 ((k : ℝ≥0)⁻¹ • E.v565840.v892529 (0, 1)) ^ 2 + 4 * w225675 w ^ 2 / k := by
    rw [hΨ]; exact w354342
  have hm1 : k * m' = (k * m' - 1) + 1 := by omega
  have w962925 : s.w109547 5 ≤ 1 / 2 := by
    unfold Sc.w109547
    rw [inv_pow, inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num
    linarith only [le_self_pow₀ l1 (show 5 ≠ 0 by norm_num), w568345]
  have w828569 : 0 ≤ s.w109547 5 := by unfold Sc.w109547; exact pow_nonneg (inv_nonneg.2 w702372.le) _
  have w786746 : ((k : ℝ≥0)⁻¹ : ℝ) ≤ 1 := by
    push_cast
    exact inv_le_one_of_one_le₀ (by exact_mod_cast w450000)
  have w456038 : (1 : ℝ) ≤ k := by exact_mod_cast w450000
  have w616971 : ∀ p : w353565 10 s.J, ((dist (A.w420401 p.1 u) ((𝒮 p).v133105 (uo p)) ≤ e ∧ w652623 (T.low p) c I δ (uo p)) ∧
      (∀ E' : w904492.v999155 (A.res p.1).M k, Z.w540751 p.1 E' → ∀ x : ℤ × ℤ, E'.w932892 (x.1, x.2) →
        dist (A.w420401 p.1 (Z.v892529 (v385319 x))) (E'.v892529 (x.1, x.2)) ≤ s.w109547 5)) ∧
      ((∀ a b, a ≠ b → ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b) ∧ ∀ a, ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ)) →
      Q p ∧ dist (A.w420401 p.1 y.w219048) ((𝒮 p).v133105 (w115439 p)) ≤ e + 5 ∧
        dist (g p.1 • uo p) (uo p) ≤ 3 * √Ψ + 2 * e + 5 := by
    rintro p ⟨⟨⟨hd, hab⟩, hf⟩, hnd⟩
    have hq : Q p := ⟨hnd, hab⟩
    set P := p.1 with hP
    have hc : Function.Injective fun a => ((v a : ℤ) : AlgebraicClosure (ZMod P)) :=
      w439130.E.w999802.w282232.w068215 (P : ℕ) hnd.1
    have h0 : ∀ a, ((v a : ℤ) : AlgebraicClosure (ZMod P)) ≠ 0 := fun a h =>
      hnd.2 a ((CharP.intCast_eq_zero_iff _ (P : ℕ) _).1 h)
    set E' := w439130.E.w999802.w282232.v259673 (M := (A.res P).M) v hc (fun a => A.w420401 P (E.z a)) E.R
      (fun a => v746865.w267651 _ (E.int a)) with w745764
    have w418967 : Z.w540751 P E' := ⟨fun _ => rfl, fun _ => rfl, rfl⟩
    have w413722 : dist (A.w420401 P w) ((𝒮 p).v133105 (uo p)) ≤ 2 + e :=
      (dist_triangle _ (A.w420401 P u) _).trans (add_le_add ((w586893 P w u).trans (by linarith only [w598256])) hd)
    have e0 : 0 ≤ e := dist_nonneg.trans hd
    refine ⟨hq, ?_, ?_⟩
    · have e1 : dist (A.w420401 P y.w219048) (A.w420401 P y) ≤ 2 := by
        refine (w586893 P _ _).trans ?_
        rw [show y.w219048 = y.v933416 (-y.v463997) from rfl, w560912.w287306 (w280452 A), abs_neg, mean']
        linarith only [w352493]
      have w338928 : E'.w932892 (((0 : ℤ) : AlgebraicClosure (ZMod P)), ((1 : ℤ) : AlgebraicClosure (ZMod P))) :=
        w439130.E.w999802.w282232.w786293 _ _ _ _ _ fun a => by simpa using h0 a
      have f1 := hf E' w418967 (0, 1) w338928
      have f2 := w439130.E.w999802.w282232.w880528 (𝒮 p) hc (fun a => A.w420401 P (E.z a)) E.R
        (fun a => v746865.w267651 _ (E.int a)) h0 (fun a => g (v a) • uo p)
      have w207706 : ∑ a, dist (A.w420401 P (E.z a)) ((𝒮 p).v133105 (g (v a) • uo p)) ≤ k * (2 + e) := by
        have := Finset.sum_le_card_nsmul Finset.univ
          (fun a => dist (A.w420401 P (E.z a)) ((𝒮 p).v133105 (g (v a) • uo p))) (2 + e) fun a _ => by
          rw [w081051, w484024, w379801.w787094, _root_.dist_smul]
          exact w413722
        rwa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      have e2 : dist (A.w420401 P y) ((𝒮 p).v133105 (w115439 p)) ≤ s.w109547 5 + (2 + e) := by
        simp only [w427218, hq, ↓reduceIte]
        rw [w379801.w460046, hy, v746865.w817772, w903466.v039638]
        have := (dist_triangle _ _ _).trans (add_le_add f1 (f2.trans w207706))
        rw [NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ (by linarith only [w456038])]
        linarith only [this, mul_nonneg (sub_nonneg.2 w456038) w828569]
      linarith only [dist_triangle (A.w420401 P y.w219048) (A.w420401 P y) ((𝒮 p).v133105 (w115439 p)), e1, e2, w962925]
    · have w376869 : 8 * k ≤ (P : ℕ) := by
        have : (8 * k : ℝ) ≤ (P : ℕ) := by
          calc (8 * k : ℝ) ≤ 8 * s.J := by linarith only [hku, hJ2]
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
            s.w109547 5 := fun x hx => by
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
      have w998745 : dist (g P • A.w420401 P w) (A.w420401 P w) ≤ 3 * √Ψ + 2 * s.w109547 5 := by
        rw [hΨ, ← w381964]
        exact mv
      rw [← w379801.w739804 (𝒮 p), w379801.w787094]
      have t1 : dist (g P • (𝒮 p).v133105 (uo p)) (g P • A.w420401 P w) ≤ 2 + e := by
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
  have h3 : 3 ≤ k := by exact_mod_cast (show (3 : ℝ) ≤ k by linarith only [w794563, w568345])
  have hlk : (s.w900349 : ℝ) ≤ k := by rw [Sc.w900349, Real.coe_toNNReal _ w702372.le]; exact w794563
  have w253514 : ∀ a, (v a : ℝ) ≤ s.J ^ 40 := fun a => (w087302 a).trans (pow_le_pow_right₀ w585370 (by norm_num))
  have w914168 : ∀ p, Q p → v050344 (w886509 I') (w115439 p) ∧ w652623 (T.low p) c I' (δ + 2) (w115439 p) := fun p hq => by
    simp only [w427218, hq, ↓reduceIte]
    have num := hs.numeric p
    have hinj : Function.Injective fun a => ((v a : ℕ) : ZMod (p.1 : ℕ)) := fun a b h =>
      w439130.E.w999802.w282232.w068215 (K := ZMod (p.1 : ℕ)) (p.1 : ℕ) hq.1.1 (by simpa using h)
    exact w796676 (T.low p) c i v num.1 num.2.1 w425939 w423175 le_rfl hmem
      ((st.fix p).mono (w114564.w945478 sub))
      (fun E hE hind => hq.2 E hE (hind.mono (fun _ _ h => h) (w114564.w945478 sub))) h3 hlk w253514 hinj
  have hnorm : w225675 y.w219048 ^ 2 ≤ w225675 u ^ 2 - Ψ + 23 * s.lam * v594492 s ^ 2 := by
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
    exact w439130.E.w999802.w282232.w685912 (w603083 u) (w603083 w) hr hu w794563 w568345 (by linarith only [w673434]) w100907 hy0
  refine ⟨Ψ, y.w219048, w115439, ⟨w617307.mono (by linarith only [w314851]) le_rfl, fun j hj => Finset.mem_insert_of_mem (st.mem j hj),
    fun p => ?_, good.mono hε fun p hp => ⟨(w616971 p hp).2.1, (w914168 p (w616971 p hp).1).2⟩⟩, hnorm,
    good.mono hε fun p hp => (w616971 p hp).2.2⟩
  by_cases hq : Q p
  · exact (w914168 p hq).1
  · simp only [w427218, hq, ↓reduceIte]
    exact fun h _ => w834850 h

end ErdosWoods.Three.Residue
