import Three.Residue.Start
import Three.Residue.Transport
import Three.Residue.Shear

/-!
# The diagonal row of each residue tower

After scaling back by λ, the angular discrepancy is less than
δ. We use three shears to avoid an extra square root, then
truncate the rational representative back to range t+1.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators
open w439130.E.w999802

open private w439130.E.w999802.w993482 from P.M56764

theorem Window.unit_cost [v080436] {s : Sc} (h : Window s) {j : ℕ} (hj : j ≤ 2) :
    s.lam⁻¹ * (3 * boost s ^ j * fund s) ≤ narrow s := by
  have pp := h.positive
  have hs : 6000 * boost s ^ j ≤ 166 * 10^14 * cycles s ^ 8 * v594492 s ^ 20 := by
    calc
      _ ≤ 6000 * boost s ^ 2 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.boost_one hj) (by norm_num)
      _ = (6000 * 16384 ^ 2 * 10 ^ 4) * cycles s ^ 8 * v594492 s ^ 20 := by
        rw [boost,accuracy,inv_inv]
        ring
      _ ≤ _ := by
        have := h.pos
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by norm_num) (by positivity)) (by positivity)
  rw [inv_mul_le_iff₀ pp]
  calc
    _ = (6000 * boost s ^ j) * (s.lam^4 / v594492 s^2 * tariff s) := by unfold fund credit; ring
    _ ≤ (166 * 10^14 * cycles s ^ 8 * v594492 s ^ 20) * (s.lam^4 / v594492 s^2 * tariff s) :=
      mul_le_mul_of_nonneg_right hs (by have := h.pos; have := h.tariff_pos; positivity)
    _ ≤ s.lam * narrow s := by
      have ht := h.pos
      have hz := h.cycle_one
      unfold narrow tariff spread friction
      have heq1 : (166 * 10^14 * cycles s ^ 8 * v594492 s ^ 20) *
          (s.lam^4 / v594492 s^2 * (3 * 10^15 * cycles s^8 * (2 * 10^76 * cycles s^42))) =
          (996 * 10^105) * (s.lam^4 * v594492 s^18 * cycles s^58) := by
        field_simp; ring
      have heq2 : s.lam * (s.lam ^ 3 * (v594492 s ^ 18 * (10^108 * cycles s^58))) =
          10^108 * (s.lam^4 * v594492 s^18 * cycles s^58) := by ring
      rw [heq1, heq2]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

set_option maxHeartbeats 1800000 in
theorem Window.terminal [v080436] {s : Sc} (adm : Window s)
    {A : v746865} {d : v622112 A} (hA : d.w339979 2000)
    {𝒮 : w181769.w889322 A 2 10 s} (T : Towers 𝒮) (j : ℕ) (hj : j ≤ 2)
    (round : Lifted d T j j) (V : w131897 → ℤ) (w104601 : w323743 s 2 10 V)
    (hV : ∀ ω, |(V ω : ℝ)| ≤ s.v115716 2 10 (ex 2 j)) :
    ∃ y, IsRat d y (v594492 s + 1) (narrow s) ∧
      w181769.w076961 𝒮 (accuracy s) (accuracy s) y (fun p => (𝒮 p).T.G j) V := by
  obtain ⟨y, eqv, w305471, lifts⟩ := round
  have ht := adm.big
  have w160814 := adm.smul_scale
  have hbase : 1 ≤ s.v929462 2 10 := Nat.ceil_pos.2 (pow_pos adm.size.Jpos _)
  obtain ⟨u, hu, lift⟩ := lifts V w104601 fun ω => (hV ω).trans (by
    exact_mod_cast v887503.w622667 hbase (by unfold ex; omega))
  have hΘ := adm.boost_one
  have hε0 : 0 < slender s := adm.slender_pos
  have w227212 : boost s ^ j ≤ boost s ^ 2 := pow_le_pow_right₀ hΘ hj
  have w076856 := adm.epsilon
  have w400209 : accuracy s ≤ 1 := by linarith only [adm.tol]
  have hXE : boost s ^ j * slender s * 1000 ≤ accuracy s := by
    linarith only [adm.boost_error, mul_le_mul_of_nonneg_right w227212
      hε0.le]
  have w076789 : 100 ≤ accuracy s * s.lam := by linarith only [adm.lam_eps]
  have key : ∀ p : w353565 10 s.J, (w838105 (boost s ^ j * slender s * s.lam) (fun E => s.w900349 • (T.low p).G j E) (y p) ∧
      (w838105 (boost s ^ j * slender s * s.lam) (y p) fun E => s.w900349 • v645221 (T.high p) (j - j) j E) ∧
      ∀ E, w369767 E → w225675 (w962033 (y p E)) ≤ 2 * (boost s ^ j * slender s * s.lam)) →
      ∀ E, w369767 E → dist (y p E) (s.w900349 • (T.low p).G j E) ≤ 3 / 5 * accuracy s * s.lam := by
    rintro p ⟨lo, up, nu⟩ E hE
    rw [Nat.sub_self, w439130.E.w999802.w993482] at up
    have le : v066965 s ≤ shadow s := by
      rw [adm.shadow_eq]
      exact le_add_of_nonneg_right (by positivity)
    have hj' : (j : ℝ) ≤ 2 := by exact_mod_cast hj
    have hdiff : (j : ℝ) * (v489123 (shadow s) - v489123 (v066965 s)) ≤ accuracy s ^ 2 / 16 := by
      rcases le_total 0 (v489123 (shadow s) - v489123 (v066965 s)) with h | h
      · exact (mul_le_mul_of_nonneg_right hj' h).trans adm.shadow_gap
      · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) h).trans (by positivity)
    have hl := adm.positive
    have hclose : ∀ Z, w369767 Z → dist (s.w900349 • (T.low p).G j Z)
        (s.w900349 • (T.high p).G j Z) ≤ accuracy s * s.lam / 4 := by
      intro Z hZ
      refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
      refine (nested_distance (T.low p) (T.high p) (adm.numeric p).2.1
        (adm.numeric p).2.2.1 le j Z hZ).trans ?_
      rw [w160814]
      exact (mul_le_mul_of_nonneg_left hdiff (sq_nonneg _)).trans_eq (by ring)
    have he := three_shears (w352282.w238697 ((T.low p).good j).w228972 s.w900349)
      (eqv p) lo up hclose nu E hE
    linarith only [he, mul_le_mul_of_nonneg_right hXE hl.le,
      mul_pos w076856 hl]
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
        (((𝒮 p).T.w907751 _ hj).w252960 E hE).v463997⟩) w104601 (by linarith only [hXE, w238992, w400209])
    (by linarith only [hXE,w238992,w873707])
    (hu.smul hA s.w900349⁻¹) w135209
  have hti : s.w109547 1 * (accuracy s * s.lam) = accuracy s := by
    rw [show s.w109547 1 * (accuracy s * s.lam) = accuracy s * (s.lam * s.w109547 1) by ring, adm.scaled_error, mul_one]
  have w829122 := mul_le_mul_of_nonneg_left w076789 (adm.tiny 1).le
  refine ⟨G, hG.mono le_rfl ?_, w073079.mono (by linarith only [hXE,w238992,w076856])
    (by linarith only [hXE,w238992,w076856,w829122,hti])⟩
  rw [NNReal.coe_inv, w160814]
  exact adm.unit_cost hj

end ErdosWoods.Three.Residue
