import Three.Levels.NodeBounds

/-!
# Translation on the negative half-line

Adapted from P.M04019. The logarithmic factor is at most t².
Together with kρ₀ ≤ t^49 this gives a tail of at most t^99.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Levels
open w357961 w357961.w075803 w903466
open w403962 w403962.w816080

variable {A : v746865} {d : v622112 A}

namespace Parameters
variable {S : w361980 d 2} {J t : ℝ} {Q : ℕ} (h : Parameters S J t Q)



include h

theorem tail :
    let K := frame S J t Q
    let X := K.k * K.ρ₀
    186 * (X : ℝ)^2 * Real.log (2 * K.k * X) ≤ J := by
  let K := frame S J t Q
  let X := K.k * K.ρ₀
  have h1 := h.ht.one
  have ht := h.ht.pos
  have hk : (K.k:ℝ) ≤ t ^ 6 := h.count
  have hρ : (K.ρ₀:ℝ) ≤ t ^ 43 := (Nat.floor_le (pow_nonneg h.ht.pos.le 43)).trans (pow_le_pow_right₀ h.ht.one (by decide))
  have hX : (X:ℝ) ≤ t ^ 49 := by
    dsimp only [X]
    rw [Nat.cast_mul, show 49 = 6 + 43 by decide, pow_add]
    exact mul_le_mul hk hρ (by positivity) (by positivity)
  have h₂ : 2 ≤ t := by linarith only [h.huge]
  have hl : Real.log (2 * K.k * X) ≤ 56*Real.log t := by
    rcases eq_or_ne (2 * (K.k:ℝ) * X) 0 with e|e
    · rw [e,Real.log_zero]
      exact mul_nonneg (by norm_num) (Real.log_nonneg h1)
    have he : 0 < 2 * (K.k:ℝ) * X := lt_of_le_of_ne (by positivity) e.symm
    have cmp : 2 * (K.k:ℝ) * X ≤ t^56 := calc
      _ ≤ t * t^6 * t^49 := by gcongr
      _ = _ := by ring
    refine (Real.log_le_log he cmp).trans ?_
    rw [Real.log_pow]
    push_cast
    exact le_rfl
  have hlog : 10416 * Real.log t ≤ t := by
    have ht' := Real.log_le_sub_one_of_pos (show 0 < t/21000 by positivity)
    rw [Real.log_div ht.ne' (by norm_num)] at ht'
    have h' := Real.log_le_log (by norm_num : (0:ℝ) < 21000) (by norm_num : (21000:ℝ) ≤ 2^15)
    rw [Real.log_pow] at h'
    push_cast at h'
    linarith only [ht', h', Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num), h.ht.large]
  have hl0 := Real.log_nonneg h1
  calc
    _ ≤ 186 * (X:ℝ)^2 * (56*Real.log t) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ ≤ 186 * (t^49)^2 * (56*Real.log t) := by gcongr
    _ = (10416 * Real.log t) * t^98 := by ring
    _ ≤ t * t^98 := mul_le_mul_of_nonneg_right hlog (by positivity)
    _ = t^99 := by ring
    _ ≤ J := h.ht.height

theorem negative (hN : Decoupled.ValidBase (frame S J t Q)) :
    (frame S J t Q).w291762 := by
  obtain ⟨-, -, w273730, w479898, w674138, -⟩ := w466854.w855664
  obtain ⟨-, -, -, -, -, -, -, -, -, -, w546358, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w946861,
    -⟩ := w982958.w485728
  set K := frame S J t Q
  have hJ1 : (1 : ℝ) ≤ J := hN.w388164
  have hρ : (K.ρ₀ : ℝ) ≤ t ^ 43 := (Nat.floor_le (pow_nonneg h.ht.pos.le 43)).trans (pow_le_pow_right₀ h.ht.one (by decide))
  have ht20 : 20 ≤ t := by linarith only [h.huge]
  have hJ20 : 20 ≤ J := by linarith only [h.height]
  have w053627 : 2 ≤ K.k := hN.nodes.1
  have w306636 : 0 < K.k := by omega
  have hk8 : (K.k : ℝ) ≤ t ^ 6 := h.count.trans (pow_le_pow_right₀ h.ht.one (by decide))
  have w798810 : 9 ≤ J := by linarith only [hJ20]
  intro σ _ _ Z z α γ a y w660186
  have hfin : A.w152852 y := w660186.rep.1.1
  obtain ⟨F⟩ := w273730 Z z α γ y K.ρ₀ K.k K.k (fun v : Fin K.k => ((v : ℕ) : ℤ) + 1) 0 w660186.w024166
    w660186.ne (fun v w e => Fin.ext (by simpa using e))
    (fun v => by have := v.isLt; rw [abs_of_nonneg (by positivity)]; omega)
    w306636 hfin w660186.w456294.1
  have w112801 : ∀ s : ℕ, F.v732368 (-(s : ℤ), 1) := fun s =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by dsimp only; omega⟩
  refine ⟨fun s => F.v368323 (-(s : ℤ), 1), fun s hs => ?_, fun s u G L a₀ hs hu hL => ?_⟩
  · have w328243 : z γ + t ^ 2 ≤ z α := w660186.w938749
    have hπ : (K.k : ℝ) * Real.exp (z γ - z α) ≤ K.π :=
      h.angle (by linarith only [w328243])
    have hsum : ∑ x, (a x : ℝ) ≤ t ^ 3 :=
      w660186.sum_le.trans h.q28
    obtain ⟨-, hD, -, hrep⟩ :=
      nodeStep F S J t a _ _ _ (-(s : ℤ), 1) h.num ht20 hJ20 h.root_twice h.tall (by decide)
        w660186.ne w660186.w024166.1 hfin w660186.rep.2 hsum w660186.w903596
        ⟨w306636, h.count⟩ hk8 hρ w660186.w456294.2 (w112801 s) (by
          have e : w357961.ht (-(s : ℤ), 1) = Real.log ((max s 1 : ℕ) : ℝ) := by simp [w357961.ht]
          have hm : (1 : ℝ) ≤ ((max s 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right s 1
          rw [e, Real.log_le_iff_le_exp (by linarith), Nat.cast_max, Nat.cast_one]
          exact max_le hs (Real.one_le_exp (by linarith)))
    have fib := w674138 F S (-(s : ℤ), 1) hfin (w112801 s)
    have w534835 := w946861 S _ _ _ _ _ _ (K.k : ℝ≥0) hrep
    rw [smul_inv_smul₀ (by exact_mod_cast w306636.ne' : (K.k : ℝ≥0) ≠ 0)] at w534835
    refine ⟨⟨fib.1, fib.2.1.mono (by have := hN.nodes.2.1; omega), hD.trans ?_⟩, ?_⟩
    · change J ^ 2 ≤ ((2 : ℕ) : ℝ) * J ^ 2
      push_cast
      nlinarith [sq_nonneg J]
    · refine w546358 S _ _ _ _ _ _ _ _ _ w534835 ?_ ?_ ?_
      · rw [NNReal.coe_natCast]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact h.node_precision hN
      · push_cast
        linarith
      · change ((1 : ℕ) : ℝ) * J ^ 6 + J ^ 5 ≤ ((2 : ℕ) : ℝ) * J ^ 6
        push_cast
        linarith [pow_le_pow_right₀ hJ1 (by norm_num : 5 ≤ 6)]
  · have w012489 : F.w220366.w932892 (0, 1) := by simpa [v385319] using w479898 F (0, 1) (by simpa using w112801 0)
    have w041592 : F.w220366.w932892 (((-(s : ℤ) : ℤ) : ℚ), 1) := by simpa [v385319] using w479898 F _ (w112801 s)
    obtain ⟨c, hc1, w009678, hc3⟩ := w620020.w805959.w382108 A d K.k F.w220366 (-(s : ℤ)) u G
        L a₀ w053627 (by omega)
      (dvd_neg.2 (Int.natCast_dvd_natCast.2 hu)) w012489 w041592 hL
    refine ⟨c, hc1, w009678, ?_⟩
    have e0 : F.v368323 (-((0 : ℕ) : ℤ), 1) = F.w220366.v892529 (0, 1) :=
        by simp [w466854.w954849.v368323, v385319]
    have w410163 : F.v368323 (-(s : ℤ), 1) = F.w220366.v892529 (((-(s : ℤ) : ℤ) : ℚ), 1) := by
      simp only [w466854.w954849.v368323, v385319, Int.cast_one]
    dsimp only
    rw [e0, w410163]
    refine hc3.trans ?_
    have hz : ∀ v, d.D (F.w220366.z v) = d.D y := fun v => by
      rw [F.w529160 v]
      exact d.w316874 (F.translation v) hfin
    have w181890 : F.w220366.w492462 = K.k * K.ρ₀ := by
      simp only [w904492.v999155.w492462, F.w282092, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    have htail : 186 * ((K.k * K.ρ₀ : ℕ) : ℝ)^2 * Real.log (2 * K.k * ((K.k * K.ρ₀ : ℕ) : ℝ)) ≤ J := h.tail
    have w439717 : K.J = J := rfl
    unfold w620020.w453009
    simp only [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, w181890,
      F.w634693, w439717]
    linarith

end Parameters

end ErdosWoods.Three.Levels
