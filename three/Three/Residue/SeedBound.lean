import Three.Residue.Harness

/-!
# Energy iteration estimates

In the balanced iteration the number of steps k is controlled by
2(amplitude s)²/(5ε²). Angular tests grow by just 2/mesh at each step.
Bounding the perturbation in the energy by ε²λ gives the
required control with λ ≥ t⁴¹/2. The arithmetic estimates below
adapt Project 11's P.M09101 to this scale.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators
open w439130.E.w999802
theorem iteration_bounds {t l ε n k : ℝ} (ht : 100 ≤ t) (hε : 0 < ε) (w316566 : ε ≤ 1)
    (hP : 10^6 * t ^ 2 ≤ ε ^ 2 * l)
    (hn1 : 1 ≤ n) (hn : n ≤ t) (w532320 : 0 ≤ k) (hk : 5 * ε ^ 2 * k ≤ 2 * t ^ 2) :
    4 * k ≤ l ∧ 46 * l * t ^ 2 ≤ (ε * l / 52) ^ 2 ∧
      n * (2 * k * l⁻¹ ^ 3 + 2 * l⁻¹ ^ 3) ≤ ε ∧ 2 * k * l⁻¹ ^ 3 ≤ ε ∧ l⁻¹ ≤ t / 2000 := by
  have tp : 0 < t := by linarith only [ht]
  have hl : 0 < l := pos_of_mul_pos_right ((by positivity : 0 < 10^6 * t ^ 2).trans_le hP) (sq_nonneg _)
  have he : ε ^ 2 * l ≤ ε * l := by nlinarith
  have hs : t ≤ ε * l := by nlinarith
  have hu : ε * l ≤ l := mul_le_of_le_one_left hl.le w316566
  have hll : l ≤ l ^ 2 := by nlinarith
  have nsmall : 5000 * k ≤ l := by
    apply le_of_mul_le_mul_left _ (pow_pos hε 2)
    linarith only [hk,hP,sq_nonneg t]
  have tw : 2 * k + 2 ≤ l := by linarith
  have q : n * (2 * k * l⁻¹ ^ 3 + 2 * l⁻¹ ^ 3) ≤ ε := by
    have e : n * (2 * k * l⁻¹ ^ 3 + 2 * l⁻¹ ^ 3) = n * (2 * k + 2) / l ^ 3 := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have : n * (2 * k + 2) ≤ t * l := mul_le_mul hn tw (by linarith) tp.le
    exact this.trans ((mul_le_mul hs hll hl.le (by positivity)).trans_eq (by ring))
  refine ⟨?_, ?_, q, ?_, ?_⟩
  · linarith only [nsmall, w532320]
  · linarith only [mul_le_mul_of_nonneg_right hP hl.le,mul_nonneg hl.le (sq_nonneg t)]
  · refine le_trans ?_ q
    exact (le_add_of_nonneg_right (by positivity)).trans (le_mul_of_one_le_left (by positivity) hn1)
  · rw [inv_le_iff_one_le_mul₀ hl]
    nlinarith

theorem start_score {L a : ℝ} (hL : 100 ≤ L) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    score L a ≤ 3 := by
  have hl : 0 < L := by linarith
  have h := smooth_le (L:=L) ha zero_le_one (by simpa using ha' : a ≤ 0 + 1)
  rw [show smooth L 0 = L by rw [smooth, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hl.le]] at h
  rw [score,← Real.log_le_log_iff (Real.exp_pos _) (by norm_num : (0:ℝ)<3),Real.log_exp,div_le_iff₀ hl]
  have hh := Real.log_le_log (by norm_num : (0:ℝ) < 2^3) (show (2:ℝ)^3 ≤ 3^2 by norm_num)
  rw [Real.log_pow,Real.log_pow] at hh
  push_cast at hh
  linarith only [h,hL,mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le hl.le,
    mul_le_mul_of_nonneg_right hh hl.le]

theorem Window.angular [v080436] {s : Sc} (h : Window s) {k : ℝ}
    (e : 5 * slender s ^ 2 * k ≤ 2 * amplitude s ^ 2) : 2*k / rim s ≤ depth s/2 := by
  rw [div_le_iff₀ h.rim_pos]
  linarith only [h.steps_max e,sq_nonneg (mesh s),h.rim_capacity]

theorem Window.initial_ledger [v080436] {A : v746865} {d : v622112 A}
    {s : Sc} {𝒮 : w181769.w889322 A 2 10 s} (hs : Window s)
    {u : A.M.F} {uo : ∀ p, (𝒮 p).W.M.F} (hu : d.D u ≤ s.lam^2)
    (h : ∀ p : w353565 10 s.J, dist (A.w420401 p.1 u) ((𝒮 p).v133105 (uo p)) ≤ 1)
    (Z : Finset (w353565 10 s.J)) :
    ledger d 𝒮 u uo Z ≤ cap s 0 * countSites s := by
  have h1 := (mul_le_mul_of_nonneg_left hu hs.rate_pos.le).trans hs.start_cost
  have h2 := Finset.sum_le_card_nsmul Z (fun p => score (mesh s)
      (dist (A.w420401 p.1 u) ((𝒮 p).v133105 (uo p)))) 3
    (fun p _ => start_score hs.mesh_floor dist_nonneg (h p))
  rw [nsmul_eq_mul] at h2
  have h3 : (Z.card : ℝ) ≤ countSites s := Nat.cast_le.mpr (w353565.v728609 Z)
  rw [ledger,balance, cap,Nat.cast_zero,zero_mul,add_zero]
  exact (add_le_add h1 h2).trans (by linarith only [h3])

end ErdosWoods.Three.Residue
