import Three.Residue.StepError
import Three.Residue.BoxStep

/-!
# The successor step between the residue towers

Two lower rows are paired in a common box and projected into
the next level. The local geometric comparison is from Project 11
(P.M79209), with the range and height now paid by the actual
two-level amplification budget.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators
open w439130.E.w999802
open w439130.E.w969710
open private w439130.E.w999802.w597359 from P.M79209
open private w439130.E.w999802.w893235 from P.M79209
open private w439130.E.w999802.w101969 from P.M79209
open private w439130.E.w999802.w982939 from P.M79209
open private w439130.E.w999802.w467160 from P.M79209
open private w439130.E.w999802.w917406 from P.M79209
open private w439130.E.w999802.w264680 from P.M79209
open private w439130.E.w999802.w144679 from P.M79209

set_option maxHeartbeats 2400000 in
theorem Window.successor [v080436] {s : Sc} (hadm : Window s)
    {A : v746865} {d : v622112 A} (hA : d.w339979 2000)
    {𝒮 : w181769.w889322 A 2 10 s} (T : Towers 𝒮)
    (k j : ℕ) (hkj : k ≤ j) (hjn : j < 2)
    (h1 : Lifted d T k (j+1)) (h0 : Lifted d T k j) :
    Lifted d T (k+1) (j+1) := by
  have w520156 : w227708 := w277482
  have w807693 : w579417 := w674525
  have w765590 : w040190 := w807624
  have hB : w561869 := w369580 w247105
  have w100089 : w578497 := w446698 w300958 hB (w657601 w247105 hB) w524953
  have w450110 : w742529 := w659575
  have w499320 : w570073 := w622275 w200545
  have w565256 : w340348 := w261461
  have w644980 : w542658 := w515211
  have w104071 : w863848 := w337807
  obtain ⟨y, w716559, w167360, hyL⟩ := h1
  obtain ⟨y', w229982, w510323, w842990⟩ := h0
  have w006770 := hadm.numeric
  have w653026 := hadm.rho_one
  have w989468 := hadm.boost_lower
  have w911673 := hadm.slender_room
  have w451782 := hadm.step_size
  have w463900 := hadm.size_log
  have ht := hadm.big
  have w317992 := hadm.room (show 2 ≤ 159 by decide)
  have w239942 : 1 ≤ s.lam := by linarith only [hadm.scale]
  have w308795 := hadm.four
  have w038255 := hadm.one
  have w846707 := hadm.pos.le
  have w168213 : (1 : ℝ) ≤ rho s := by exact_mod_cast w653026
  have hε := hadm.slender_pos
  have w650868 := hadm.boost_one
  have w732630 := Real.sqrt_nonneg (v594492 s * slender s)
  have hσ1 : √(v594492 s * slender s) ≤ 1 := Real.sqrt_le_one.mpr hadm.slender_bound
  have w042606 := Real.sq_sqrt (mul_nonneg w846707 hε.le)
  have w160814 := hadm.smul_scale
  have hk := lt_of_le_of_lt hkj hjn
  obtain ⟨w570428, w074350, w809400, w888237, w539055, w892391⟩ := hadm.step_room hk
  obtain ⟨n1, w533896, w211120, w002111, w282909, w829801, w861260⟩ :=
    step_error (e := boost s ^ k * slender s * s.lam) (d := boost s ^ k * √(v594492 s * slender s) * s.lam) ht w168213
      w989468 hε w911673 w732630 hσ1 w042606 (one_le_pow₀ w650868) (hadm.boost_room hk) rfl rfl
  rw [← show s.w109547 1 = s.lam⁻¹ ^ 1 from rfl] at w533896 w211120
  set θ := w938979 (shadow s) s.w900349 with w606571
  have h7 : ∀ p : w353565 10 s.J, 7 ≤ (p.1 : ℕ) := fun p => (w006770 p).1.w023496
  choose y₄ w962612 using fun p => w520156 (W := (𝒮 p).W) θ (h7 p) (w716559 p) (w229982 p)
  have hθ : (θ : ℝ) ≤ 2 * s.lam := by
    have hη : 0 ≤ shadow s := hadm.shadow_range.1.le
    rw [w606571, w938979, Real.coe_toNNReal', w160814]
    exact max_le (by nlinarith) (by linarith)
  have w448083 : ∀ {i i' : ℕ}, i ≤ i' → s.v115716 2 10 i ≤ s.v115716 2 10 i' := fun h => by
    have hb : 1 ≤ s.v929462 2 10 := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by
      have : (1 : ℝ) ≤ s.J := w239942.trans ((le_self_pow₀ w239942 (by norm_num)).trans w308795)
      positivity)).ne'
    exact Nat.add_le_add_right (Nat.pow_le_pow_right hb h) 2
  have w461590 := s.w361384 2 10 1
  have w931667 := s.w361384 2 10 (2 * 2 + 50 - k)
  have : NeZero (s.v115716 2 10 1) := ⟨by omega⟩
  have : NeZero (s.v115716 2 10 (2 * 2 + 50 - k)) := ⟨by omega⟩
  obtain ⟨B, -, -⟩ := w060629 w931667 w461590 (w688841 := 0) (w369714 := 1) fun h => Nat.zero_ne_one (congrArg Prod.snd h)
  have hX : w369767 B.X := v887503.w256805 w931667 B.w688841
  have hY : w369767 B.Y := v887503.w256805 w461590 B.w369714
  have w713293 : w369767 B.w864864 := hX.w205776 _
  have h1K : s.v115716 2 10 1 ≤ s.v115716 2 10 (2 * 2 + 50 - k) := w448083 (by omega)
  obtain ⟨u1, w251492, w702955⟩ := hyL (w136914 B.X) (hadm.on_grid _ _ ((hadm.size_bumps le_rfl).trans h1K) hX) (w439130.E.w999802.w144679 B.X)
  obtain ⟨u0, w639214, w140355⟩ := w842990 (w136914 B.Y) (hadm.on_grid _ _ (hadm.size_bumps le_rfl) hY)
    fun ω => (w439130.E.w999802.w144679 B.Y ω).trans (by exact_mod_cast w448083 (by omega))
  obtain ⟨u, b, hu, w549478, w774095⟩ := hadm.paired hA (𝒮 := 𝒮) (k := 2 * 2 + 50 - k) (j := j) B (θ := θ) (y := y) (y₄ := y₄)
    (y' := y') (by omega) (by omega) hjn hθ w251492 w639214 w570428 w074350 n1 (fun p => ⟨w716559 p, w229982 p⟩) w962612 w702955 w140355
  have hJ1 : (1 : ℝ) ≤ s.J := w239942.trans ((le_self_pow₀ w239942 (by norm_num)).trans w308795)
  have hj1 : j + 1 ≤ 2 := hjn
  have hK' : 2 * 2 + 49 - k + 1 = 2 * 2 + 50 - k := by omega
  have hpn : ∀ p : w353565 10 s.J, ((p.1 : ℕ) : ℝ) ^ 2 ≤ 2 * (s.v115716 2 10 (2 * 2 + 49 - k) : ℝ) := fun p =>
    (w006770 p).2.2.2.trans (by
      have : (s.v115716 2 10 1 : ℝ) ≤ s.v115716 2 10 (2 * 2 + 49 - k) := by exact_mod_cast w448083 (by omega)
      linarith only [this, (by positivity : (0 : ℝ) ≤ s.v115716 2 10 1)])
  have hsize : ∀ p : w353565 10 s.J, 2 * ((p.1 : ℕ) : ℝ) ^ (j + 1) ≤ 2 * (s.v115716 2 10 (2 * 2 + 49 - k) : ℝ) ∧
      2 * (s.v115716 2 10 (2 * 2 + 49 - k) : ℝ) * s.J ^ 5 ≤ (s.v115716 2 10 (2 * 2 + 50 - k) : ℕ) ∧
      Real.log (s.v115716 2 10 (2 * 2 + 50 - k) : ℕ) ≤ s.J := fun p => by
    have hp1 : (1 : ℝ) ≤ (p.1 : ℕ) := by exact_mod_cast (p.1.2.one_lt).le
    refine ⟨?_, ?_, ?_⟩
    · have := (w006770 p).2.2.2
      have h2 : ((p.1 : ℕ) : ℝ) ^ (j + 1) ≤ ((p.1 : ℕ) : ℝ) ^ 2 := pow_le_pow_right₀ hp1 hj1
      have h3 : (s.v115716 2 10 1 : ℝ) ≤ s.v115716 2 10 (2 * 2 + 49 - k) := by exact_mod_cast w448083 (by omega)
      linarith only [this, h2, h3]
    · have := w451782 (2 * 2 + 49 - k)
      rw [hK'] at this
      calc 2 * (s.v115716 2 10 (2 * 2 + 49 - k) : ℝ) * s.J ^ 5 ≤ 2 * (s.v115716 2 10 (2 * 2 + 49 - k) : ℝ) * s.J ^ 45 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ1 (by norm_num)) (by positivity)
        _ ≤ _ := this
    · have hle : (s.v115716 2 10 (2 * 2 + 50 - k) : ℝ) ≤ (w439130.E.w999802.size 2 s 0 : ℕ) := by exact_mod_cast w448083 (by omega)
      have hpos : (0 : ℝ) < s.v115716 2 10 (2 * 2 + 50 - k) := by exact_mod_cast (by omega : 0 < s.v115716 2 10 (2 * 2 + 50 - k))
      have w308160 : 0 ≤ Real.log (w439130.E.w999802.size 2 s 0 : ℕ) := Real.log_nonneg (by
        exact_mod_cast le_trans (by norm_num : 1 ≤ 2) (s.w361384 2 10 (3 *       2 + 51 - 0)))
      have hn1 : (1 : ℝ) ≤ 2 := by norm_num
      have w536689 : s.lam ≤ s.J := (le_self_pow₀ w239942 (by norm_num)).trans w308795
      calc Real.log (s.v115716 2 10 (2 * 2 + 50 - k) : ℕ) ≤ Real.log (w439130.E.w999802.size 2 s 0 : ℕ) := Real.log_le_log hpos hle
        _ ≤ 400 * 2 * Real.log (w439130.E.w999802.size 2 s 0 : ℕ) := le_mul_of_one_le_left w308160 (by linarith only [hn1])
        _ ≤ s.J := by linarith only [w463900, w317992, w536689]
  have w712332 : ∀ p, v214822 B.w864864 id (b p) (j + 1) (2 * (s.v115716 2 10 (2 * 2 + 49 - k) : ℝ)) s.J := fun p =>
    ⟨w713293.1, w713293, w549478 p, hsize p⟩
  have w109255 : ∀ p, v214822 B.w864864 id (rho s • b p) (j + 1) (2 * (s.v115716 2 10 (2 * 2 + 49 - k) : ℝ)) s.J := fun p =>
    ⟨w713293.1, w713293, w849039.w979112 (w549478 p) _, hsize p⟩
  have w688135 := fun p (hp : ∀ E : w131897 → ZMod ((p.1 : ℕ) ^ 2), w369767 E →
      v780494 (fun ω => E ω ≠ w398963 _ (w136914 B.w864864) ω) ≤ s.J⁻¹ ^ 4 / 2 →
      dist (b p) ((y₄ p).up 2 E) ≤ 12 * (boost s ^ k * slender s * s.lam)) =>
    w499320 (rho s) (w006770 p).1 hj1 (w712332 p) (w962612 p).1 (hpn p) hp
  choose Y w556062 using fun p => w565256 (W := (𝒮 p).W) s.w900349 (w109255 p)
  have w892596 : w953472 (2 * (9 * boost s ^ k * slender s) + s.w109547 1) fun p =>
      dist (A.w420401 p.1 (rho s • u)) ((𝒮 p).v133105 (rho s • b p)) ≤
        rho s * (7 * (boost s ^ k * slender s * s.lam)) ∧
      w949109 B.w864864 id (rho s • b p) (j + 1) (2 * (s.v115716 2 10 (2 * 2 + 49 - k) : ℝ)) s.J
        (2 * rho s * (12 * (boost s ^ k * slender s * s.lam))) :=
    w774095.mono le_rfl fun p hp => ⟨by
      rw [v746865.w817772, w379801.w460046, w903466.v039638]
      exact mul_le_mul_of_nonneg_left hp.1 (rho s).2, (w688135 p hp.2.2).1⟩
  obtain ⟨w962502, w695579⟩ := hadm.correct hA (𝒮 := 𝒮) (k := 2 * 2 + 49 - k) (j := j + 1) (Q := s.v115716 2 10 (2 * 2 + 50 - k))
    (Z := B.w864864) (x := id) (v := rho s • u) (b := fun p => rho s • b p) (Y := Y) (by omega) (by omega)
    hj1 (w448083 (by omega)) (hu.smul hA _) w809400 w888237 w109255 w556062 w892596
  refine ⟨Y, fun p => (w556062 p).1, ?_, fun V hV w245832 => ?_⟩
  swap
  · rw [show 2 * 2 + 50 - (k + 1) = 2 * 2 + 49 - k by omega] at w245832
    obtain ⟨w, hw, w188908⟩ := w695579 V hV w245832
    rw [pow_succ (boost s) k]
    exact ⟨w, hw.mono w539055 w892391, w188908.mono w211120 w861260⟩
  rw [pow_succ (boost s) k, Nat.add_sub_add_right]
  refine (((w167360.v873474 w510323).v873474 w774095).v873474 w962502).mono w533896 fun p ⟨⟨⟨H1, H0⟩, Hc⟩, Hp⟩ => ⟨?_, ?_, fun E hE => (Hp E hE).trans w829801⟩
  ·
    obtain ⟨w512442, w017274, w350326⟩ := w765590 (L := T.low p) (w006770 p).1 (w006770 p).2.2.1 (w006770 p).2.1 w653026 rfl hjn
    have w643850 := (w807693 (h7 p) w017274 (w716559 p) (w229982 p) (w962612 p) w846707 Hc.2.1).1 H1.1 H0.1
    have r := w439130.E.w999802.w101969 w017274.w228972.1 s.w900349
    have w145241 := w439130.E.w999802.w982939 w450110 r.eqv (w439130.E.w999802.w101969 w017274.w228972.2.2 _)
      (w849039.w315389 (w962612 p).1 _) w350326 (w439130.E.w999802.w597359 w643850 (rho s))
    have lm := w644980 (w006770 p).1 hj1 (w109255 p) (w556062 p) r (w017274.le.1.smul s.w900349)
      ((w688135 p Hc.2.2).2.1 _ _ r.eqv (w017274.le.1.smul s.w900349) w145241)
    exact w439130.E.w999802.w893235 lm (by rw [w160814]; exact w002111)
  ·
    obtain ⟨w166199, w908310, w222972, w389869⟩ := w100089 (L := T.high p) (i := j - k) (j := j) (w006770 p).1 (w006770 p).2.2.1 w653026
      (Nat.sub_le j k) hjn
    have w273917 := H1.2.1
    rw [show j + 1 - k = j - k + 1 by omega] at w273917
    have w007433 := (w807693 (h7 p) w908310 (w716559 p) (w229982 p) (w962612 p) w846707 Hc.2.1).2 w273917 H0.2.1
    have hR : (0 : ℝ≥0) < w999028 (shadow s) s.w900349 :=
      lt_of_lt_of_le (by rw [← NNReal.coe_pos, w160814]; linarith) (w006770 p).1.le.2.1
    have hcard : √(Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ (j + 1))))) ≤ v594492 s := by
      refine w439130.E.w999802.w264680 w846707 ?_
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have hp0 : 0 ≤ Real.log ((p.1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (p.1.2.one_lt).le)
      have w971654 : ((j + 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hj1
      exact (mul_le_mul_of_nonneg_right w971654 hp0).trans (w006770 p).1.w536605.1
    have w254702 : ∀ E : w131897 → ZMod ((p.1 : ℕ) ^ (j + 1)), w369767 E →
        w225675 (rho s • w166199 E) ≤ 2 * rho s * s.w900349 * v594492 s := fun E hE => by
      rw [w889675, w160814]
      have h1 := w439130.E.w999802.w917406 hR w908310.w228972.2.2 w908310.le.2.2 hE
      have h2 : (w999028 (shadow s) s.w900349 : ℝ) ≤ 2 * s.lam := by
        rw [← w160814]; exact_mod_cast (w006770 p).1.le.2.2
      have h3 : w225675 (w166199 E) ≤ 2 * s.lam * v594492 s :=
        h1.trans (mul_le_mul h2 hcard (Real.sqrt_nonneg _) (by linarith))
      calc (rho s : ℝ) * w225675 (w166199 E) ≤ rho s * (2 * s.lam * v594492 s) :=
            mul_le_mul_of_nonneg_left h3 (rho s).2
        _ = _ := by ring
    have w789637 := w104071 (w006770 p).1 hj1 (w109255 p) (w556062 p) (w439130.E.w999802.w101969 w908310.w228972.2.2 _) w653026 w254702 w222972
      ((w688135 p Hc.2.2).2.2 w166199 _ w007433) Hp
    have hz : w762319 (v645221 (T.high p) (j - k) (j + 1)) := by
      rcases Nat.eq_zero_or_pos (j - k) with h | h
      · rw [h]
        exact ((T.high p).good (j + 1)).w228972
      · obtain ⟨i, hi⟩ : ∃ i, j - k = i + 1 := ⟨j - k - 1, by omega⟩
        rw [hi]
        exact (w100089 (L := T.high p) (i := i) (j := j) (w006770 p).1 (w006770 p).2.2.1 w653026 (by omega) hjn).choose_spec.1.w228972.1
    have w285731 := w439130.E.w999802.w467160 w450110 (w556062 p).1 w222972 (w849039.w315389 hz.eqv _) w789637 w389869
    exact w439130.E.w999802.w893235 w285731 (by rw [w160814]; exact w282909)

end ErdosWoods.Three.Residue
