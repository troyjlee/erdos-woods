import Three.Residue.Harness

/-!
# Energy iteration estimates

In the balanced iteration the number of steps k is controlled by
t⁴/(50ε²), not t⁴/(50ε³). Angular tests grow by just 2/mesh at each
step. Bounding the perturbation in the energy by ε²λ gives the
required control with λ = t¹¹⁰. The arithmetic estimates below
adapt Project 11's P.M09101 to this scale.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators
open w439130.E.w999802
theorem iteration_bounds {t l ε n k : ℝ} (ht : 100 ≤ t) (hε : 0 < ε) (w316566 : ε ≤ 1) (hP : t ^ 6 ≤ ε ^ 2 * l)
    (hn1 : 1 ≤ n) (hn : n ≤ t) (w532320 : 0 ≤ k) (hk : 50 * ε ^ 2 * k ≤ t ^ 4) :
    4 * k ≤ l * t ^ 2 ∧ 46 * l * t ^ 2 ≤ (ε * l / t) ^ 2 ∧
      n * (2 * k * l⁻¹ ^ 3 + 2 * l⁻¹ ^ 3) ≤ ε ∧ 2 * k * l⁻¹ ^ 3 ≤ ε ∧ l⁻¹ ≤ t / 20 := by
  have w846707 : 0 < t := by linarith
  have w046116 : 100 ^ 6 ≤ t ^ 6 := by gcongr
  have hl : 0 < l := by
    by_contra h
    nlinarith [pow_pos hε 2, pow_pos w846707 6, not_lt.1 h]
  have w007199 : ε ^ 2 * l ≤ ε * l := by nlinarith [pow_pos hε 1]
  have w239942 : ε * l ≤ l := by nlinarith
  have w404545 : t ^ 4 * t ^ 2 = t ^ 6 := by ring
  have w733471 : 100 ^ 2 ≤ t ^ 2 := by gcongr
  have w794563 : 50 * t ^ 2 * k ≤ l := by
    have : ε ^ 2 * (50 * t ^ 2 * k) ≤ ε ^ 2 * l := by nlinarith [pow_pos w846707 2]
    exact le_of_mul_le_mul_left this (by positivity)
  have w171090 : 2 * k + 2 ≤ l := by nlinarith
  refine ⟨by nlinarith, ?_, ?_, ?_, ?_⟩
  · rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hP hl.le, pow_pos w846707 4]
  · have e : n * (2 * k * l⁻¹ ^ 3 + 2 * l⁻¹ ^ 3) = n * (2 * k + 2) / l ^ 3 := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have : n * (2 * k + 2) ≤ t * l := mul_le_mul hn w171090 (by linarith) w846707.le
    have w038255 : t ≤ t ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
    have w591485 : 1 ≤ l := by nlinarith
    have w326185 : t ≤ ε * l := by linarith
    have hll : l ≤ l ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hll (by positivity : (0 : ℝ) ≤ ε * l)]
  · have e : 2 * k * l⁻¹ ^ 3 = 2 * k / l ^ 3 := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith [pow_pos hl 2]
  · rw [inv_le_iff_one_le_mul₀ hl]
    nlinarith

theorem start_score {L a : ℝ} (hL : 10 ≤ L) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    score L a ≤ 4 := by
  have hl : 0 < L := by linarith
  have h := smooth_le (L:=L) ha zero_le_one (by simpa using ha' : a ≤ 0 + 1)
  rw [show smooth L 0 = L by rw [smooth, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hl.le]] at h
  rw [score,← Real.log_le_log_iff (Real.exp_pos _) (by norm_num : (0:ℝ)<4),Real.log_exp,div_le_iff₀ hl,
    show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
  push_cast
  nlinarith only [h,hL,mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le hl.le]

theorem Window.angular [v080436] {s : Sc} (h : Window s) {k : ℝ}
    (e : 50 * slender s ^ 2 * k ≤ v594492 s ^ 4) : 2*k / mesh s ≤ depth s := by
  rw [div_le_iff₀ h.mesh_pos]
  have ht := h.pos
  have ht' := h.steps_max e
  have h107 : 2*k ≤ v594492 s ^ 107 := by
    linarith only [ht',pow_nonneg ht.le 107]
  exact h107.trans <| le_trans (pow_le_pow_right₀ h.one (by decide : 107 ≤ 56+54))
    ((pow_add _ _ _).le.trans (mul_le_mul_of_nonneg_right h.deep h.mesh_pos.le))

theorem Window.initial_ledger [v080436] {A : v746865} {d : v622112 A}
    {s : Sc} {𝒮 : w181769.w889322 A 2 10 s} (hs : Window s)
    {u : A.M.F} {uo : ∀ p, (𝒮 p).W.M.F} (hu : d.D u ≤ s.lam^2)
    (h : ∀ p : w353565 10 s.J, dist (A.w420401 p.1 u) ((𝒮 p).v133105 (uo p)) ≤ 1)
    (Z : Finset (w353565 10 s.J)) :
    ledger d 𝒮 u uo Z ≤ cap s 0 * countSites s := by
  have h1 := (mul_le_mul_of_nonneg_left hu hs.rate_pos.le).trans hs.start_cost
  have h2 := Finset.sum_le_card_nsmul Z (fun p => score (mesh s)
      (dist (A.w420401 p.1 u) ((𝒮 p).v133105 (uo p)))) 4
    (fun p _ => start_score hs.mesh_large dist_nonneg (h p))
  rw [nsmul_eq_mul] at h2
  have h3 : (Z.card : ℝ) ≤ countSites s := Nat.cast_le.mpr (w353565.v728609 Z)
  rw [ledger,balance, cap,Nat.cast_zero,zero_mul,add_zero]
  exact (add_le_add h1 h2).trans (by linarith only [h3])

end ErdosWoods.Three.Residue
