import Three.Residue.Start
import Three.Residue.Transport

/-!
# The diagonal row of each residue tower

After scaling back by λ, the angular discrepancy is less than
δ. We use the order comparison in Project 11's P.M56764 and
truncate the rational representative back to range t+1.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators
open w439130.E.w999802

open private w439130.E.w999802.w993482 w439130.E.w999802.w837667 from P.M56764

theorem Window.unit_cost [v080436] {s : Sc} (h : Window s) {j : ℕ} (hj : j ≤ 2) :
    s.lam⁻¹ * (3 * boost s ^ j * fund s) ≤ s.lam ^ 5 := by
  have pp := h.positive
  have hs : 3 * boost s ^ j ≤ v594492 s ^ 21 :=
    le_trans (by
      have bp := pow_le_pow_right₀ h.boost_one hj
      linarith only [bp,sq_nonneg (boost s)] : 3 * boost s ^ j ≤ 1000 * boost s ^ 2) h.boost_capacity
  rw [inv_mul_le_iff₀ pp]
  calc
    _ ≤ v594492 s ^ 21 * fund s := mul_le_mul_of_nonneg_right hs h.fund_pos.le
    _ = v594492 s ^ 115 * s.lam ^ 5 := by unfold fund; ring
    _ ≤ s.lam * s.lam ^ 5 := mul_le_mul_of_nonneg_right (h.room (by decide)) (pow_nonneg pp.le _)

set_option maxHeartbeats 1800000 in
theorem Window.terminal [v080436] {s : Sc} (adm : Window s)
    {A : v746865} {d : v622112 A} (hA : d.w339979 2000)
    {𝒮 : w181769.w889322 A 2 10 s} (T : Towers 𝒮) (j : ℕ) (hj : j ≤ 2)
    (round : Lifted d T j j) (V : w131897 → ℤ) (w104601 : w323743 s 2 10 V)
    (hV : ∀ ω, |(V ω : ℝ)| ≤ s.v115716 2 10 (ex 2 j)) :
    ∃ y, IsRat d y (v594492 s + 1) (s.lam ^ 5) ∧
      w181769.w076961 𝒮 (accuracy s) (accuracy s) y (fun p => (𝒮 p).T.G j) V := by
  have w752974 : w827872 := w599500
  have w978317 := adm.rho_one
  have w576902 := adm.boost_lower
  have w637306 := adm.shadow_gap
  have w929421 := adm.shadow_log
  obtain ⟨y, eqv, w305471, lifts⟩ := round
  have ht := adm.big
  have hl := adm.scale
  have w513829 := adm.lJ
  have w160814 := adm.smul_scale
  have hbase : 1 ≤ s.v929462 2 10 := Nat.ceil_pos.2 (pow_pos adm.size.Jpos _)
  obtain ⟨u, hu, lift⟩ := lifts V w104601 fun ω => (hV ω).trans (by
    exact_mod_cast v887503.w622667 hbase (by unfold ex; omega))
  have w916621 : (1 : ℝ) ≤ rho s := by exact_mod_cast w978317
  have hΘ := adm.boost_one
  have hε0 : 0 < slender s := adm.slender_pos
  have hinv : (v594492 s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have w316566 : slender s ≤ 1 := adm.slender_le
  have hsq : slender s ≤ √(v594492 s * slender s) := Real.le_sqrt_of_sq_le (by nlinarith only [hε0,w316566,ht])
  have w227212 : boost s ^ j ≤ boost s ^ 2 := pow_le_pow_right₀ hΘ hj
  have w966046 : 0 ≤ boost s ^ j * √(v594492 s * slender s) := by positivity
  have w076856 := adm.epsilon
  have w400209 : accuracy s ≤ 1 := by linarith only [adm.tol]
  have hXE : boost s ^ j * √(v594492 s * slender s) * 10000 ≤ accuracy s ^ 2 := by
    linarith only [adm.boost_error, mul_le_mul_of_nonneg_right w227212
      (Real.sqrt_nonneg (v594492 s * slender s))]
  have w512981 : boost s ^ j * slender s ≤ boost s ^ j * √(v594492 s * slender s) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have w076789 : 100 ≤ accuracy s * s.lam := by linarith only [adm.lam_eps]
  have key : ∀ p : w353565 10 s.J, (w838105 (boost s ^ j * √(v594492 s * slender s) * s.lam) (fun E => s.w900349 • (T.low p).G j E) (y p) ∧
      (w838105 (boost s ^ j * √(v594492 s * slender s) * s.lam) (y p) fun E => s.w900349 • v645221 (T.high p) (j - j) j E) ∧
      ∀ E, w369767 E → w225675 (w962033 (y p E)) ≤ 2 * (boost s ^ j * slender s * s.lam)) →
      ∀ E, w369767 E → dist (y p E) (s.w900349 • (T.low p).G j E) ≤ 3 / 5 * accuracy s * s.lam := by
    rintro p ⟨lo, up, nu⟩ E hE
    rw [Nat.sub_self, w439130.E.w999802.w993482] at up
    have w707163 : 0 ≤ v066965 s := by unfold v066965; positivity
    have w727716 : v066965 s ≤ 1 := pow_le_one₀ (by positivity) hinv
    have w497236 : (2 : ℝ) / rho s ≤ 2 := div_le_self (by norm_num) w916621
    have w974735 : 0 ≤ v489123 (shadow s) :=
      w439130.E.w999802.w837667 adm.shadow_range.1.le (by linarith only [adm.shadow_range.2])
    have hn : (2 : ℝ) + 1 ≤ v594492 s := by linarith only [ht]
    have hj' : (j : ℝ) ≤ 2 := by exact_mod_cast hj
    have w526400 : (j : ℝ) * v066965 s ≤ 1 :=
      calc (j : ℝ) * v066965 s ≤ v594492 s * (v594492 s)⁻¹ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) w707163
        _ = (v594492 s)⁻¹ := by field_simp
        _ ≤ 1 := hinv
    have w169351 := w752974 (T.high p) (T.low p) (adm.numeric p).2.2.1 (adm.numeric p).2.1
      ((mul_le_mul_of_nonneg_right hj' w974735).trans w929421)
      ((mul_le_mul_of_nonneg_left adm.window.w433810 (Nat.cast_nonneg j)).trans w526400) (eqv p) lo up nu E hE
    have hdiff : (j : ℝ) * (v489123 (shadow s) - v489123 (v066965 s)) ≤ accuracy s ^ 2 / 4 := by
      rcases le_total 0 (v489123 (shadow s) - v489123 (v066965 s)) with h | h
      · exact (mul_le_mul_of_nonneg_right hj' h).trans w637306
      · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) h).trans (by positivity)
    obtain ⟨D, hD⟩ : ∃ D, D = dist (y p E) (s.w900349 • (T.low p).G j E) := ⟨_, rfl⟩
    rw [← hD] at w169351 ⊢
    rw [w160814] at w169351
    set X := boost s ^ j * √(v594492 s * slender s)
    have w308160 : 0 ≤ s.lam := by linarith [sq_nonneg (v594492 s)]
    have hν : X * s.lam + 2 * (boost s ^ j * slender s * s.lam) ≤ 3 * X * s.lam := by
      linarith [mul_le_mul_of_nonneg_right w512981 w308160]
    have hX1 : X ≤ 1 := by linarith [pow_le_one₀ (n := 2) w076856.le w400209]
    have h₂ : (X * s.lam + 2 * (boost s ^ j * slender s * s.lam)) *
        (4 * s.lam + (X * s.lam + 2 * (boost s ^ j * slender s * s.lam))) ≤
        3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) :=
      mul_le_mul hν (by linarith) (by positivity) (by positivity)
    have h₃ : 3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) ≤ s.lam ^ 2 * (21 / 10000 * accuracy s ^ 2) :=
      calc 3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) = s.lam ^ 2 * (12 * X + 9 * X ^ 2) := by ring
        _ ≤ s.lam ^ 2 * (21 * X) := mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hX1 w966046]) (sq_nonneg _)
        _ ≤ s.lam ^ 2 * (21 / 10000 * accuracy s ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have h₄ := mul_le_mul_of_nonneg_left hdiff (sq_nonneg s.lam)
    have : D ^ 2 ≤ (3 / 5 * accuracy s * s.lam) ^ 2 :=
      calc _ ≤ s.lam ^ 2 * (accuracy s ^ 2 / 4) + s.lam ^ 2 * (21 / 10000 * accuracy s ^ 2) := by linarith
        _ ≤ (3 / 5 * accuracy s * s.lam) ^ 2 := by linarith [sq_nonneg (accuracy s * s.lam)]
    exact (pow_le_pow_iff_left₀ (hD ▸ dist_nonneg) (by positivity) two_ne_zero).1 this
  have w308160 : 0 < s.lam := adm.positive
  have w048902 : s.w900349 ≠ 0 := fun e => by rw [e, NNReal.coe_zero] at w160814; linarith
  have w135209 : w181769.w076961 𝒮 (9 * boost s ^ j * slender s + 9 * boost s ^ j * slender s)
      (boost s ^ j * slender s + 3 / 5 * accuracy s) (s.w900349⁻¹ • u) (fun p => (𝒮 p).T.G j) V := by
    refine w953472.mono (w953472.v873474 lift w305471) le_rfl ?_
    rintro p ⟨hp₁, hp₂⟩ E hE
    have h₁ := key p hp₂ _ (w551233.w185481 hj hE.1)
    rw [← (𝒮 p).w739804, w379801.w460046] at h₁
    have h₂ := (dist_triangle _ _ _).trans (add_le_add (hp₁ E hE) h₁)
    have h₃ := w903466.v039638 s.w900349 (A.w420401 p.1 (s.w900349⁻¹ • u)) ((𝒮 p).v133105 ((𝒮 p).T.G j E))
    rw [v746865.w817772, smul_smul, mul_inv_cancel₀ w048902, one_smul, w160814, ← v746865.w817772, T.link p j] at h₃
    show dist _ ((𝒮 p).v133105 ((𝒮 p).T.G j E)) ≤ _
    rw [T.link p j]
    exact le_of_mul_le_mul_left (h₃.ge.trans (h₂.trans_eq (by ring))) w308160
  have w238992 : accuracy s ^ 2 ≤ accuracy s := pow_le_of_le_one w076856.le w400209 two_ne_zero
  have w873707 : 100 * accuracy s ≤ 1 := by linarith only [adm.tol]
  have hUnit : ∀ p E, w369767 E → w225675 ((𝒮 p).T.G j E) ≤ 1 := by
    intro p E hE
    rw [← sq_le_one_iff₀ (w603083 _), ((𝒮 p).T.w804817 j hj E hE).1]
    have hle : (j : ℝ) ≤ 2 := by exact_mod_cast hj
    exact (mul_le_mul_of_nonneg_left adm.window.w433810 (Nat.cast_nonneg j)).trans
      (by linarith only [mul_le_mul_of_nonneg_right hle adm.eta.1.le,adm.eta.2])
  obtain ⟨G, hG, w073079⟩ := adm.truncate 𝒮 hA _ _ _ _ _ _ V (fun p E hE =>
      ⟨((𝒮 p).T.w804817 _ hj E hE).2, hUnit p E hE,
        (((𝒮 p).T.w907751 _ hj).w252960 E hE).v463997⟩) w104601 (by linarith only [hXE, w238992, w512981, w400209])
    (by linarith only [hXE,w238992,w512981,w873707])
    (hu.smul hA s.w900349⁻¹) w135209
  have hti : s.w109547 1 * (accuracy s * s.lam) = accuracy s := by
    rw [show s.w109547 1 * (accuracy s * s.lam) = accuracy s * (s.lam * s.w109547 1) by ring, adm.scaled_error, mul_one]
  have w829122 := mul_le_mul_of_nonneg_left w076789 (adm.tiny 1).le
  refine ⟨G, hG.mono le_rfl ?_, w073079.mono (by linarith only [hXE,w238992,w512981,w076856])
    (by linarith only [hXE,w238992,w512981,w076856,w829122,hti])⟩
  rw [NNReal.coe_inv, w160814]
  exact adm.unit_cost hj

end ErdosWoods.Three.Residue
