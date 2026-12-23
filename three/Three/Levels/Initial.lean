import Three.Levels.Weighted
import Three.Levels.Weights
import Three.Levels.Supply
import P.M29632

/-!
# Initial rows with split height costs

Length-two version of P.M29632, with separate height bounds on the
full weight range and on rows of mass at most 106. No numerical
hypothesis on S.w199728 beyond the level specification is needed.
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


open private w444176.w541863 from P.M29632

include h

theorem supply (hlarge : 65536 ≤ Q) : Supply (frame S J t Q) := by
  intro σ _ _ Z z a hz hcard hsum
  set K := frame S J t Q
  change 4 * Fintype.card σ ≤ 100 * Q ^ 11 at hcard
  have hc₄ : 4 * (Fintype.card σ : ℝ) ≤ 100*(Q:ℝ)^11 := by exact_mod_cast hcard
  change ∑ x, (a x : ℝ) ≤ 106 * (Q : ℝ)^22 at hsum
  have ht := h.ht.one
  have hJ := h.ht.Jpos
  have hJ₁ := ht.trans h.ht.tJ
  have hq := h.q100
  have hc : (Fintype.card σ : ℝ) * 2 ≤ t := by
    have h100 : 100 * (Q:ℝ)^11 ≤ t := by
      apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) h.ht.pos.le
      refine le_trans ?_ h.prec
      rw [mul_pow, ←pow_mul, show 34 = 1+11*3 by decide,pow_add,pow_one,←mul_assoc]
      have H : (65536:ℝ) ≤ Q := by exact_mod_cast hlarge
      exact mul_le_mul_of_nonneg_right (by linarith only [H]) (by positivity)
    linarith only [h100,hc₄,Nat.cast_nonneg (α := ℝ) (Fintype.card σ)]
  set s : ℝ := ∑ x, (a x : ℝ)
  have hs₀ : 0 ≤ s := Finset.sum_nonneg fun x _ => (a x).2
  have hs : s ≤ 106*t^2 := h.space hsum
  have bound : (Fintype.card σ : ℝ) * 2 * s ≤ t^3 / 2 := by
    have kc : (Fintype.card σ : ℝ) * 2 ≤ 100 * (Q:ℝ)^11 := by
      linarith only [hc₄,Nat.cast_nonneg (α := ℝ) (Fintype.card σ)]
    calc
      _ ≤ (100 * (Q:ℝ)^11) * (106 * (Q:ℝ)^22) := mul_le_mul kc hsum hs₀ (by positivity)
      _ = 10600 * (Q:ℝ)^33 := by ring
      _ ≤ 512 * (Q:ℝ)^34 / 2 := by
        rw [show 34 = 1 + 33 by decide,pow_add _ 1,pow_one,←mul_assoc,mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right (by linarith only [hq]) (by positivity)
      _ ≤ t^3 / 2 := div_le_div_of_nonneg_right h.prec (by norm_num)
  obtain ⟨y,fin,rnk,-,hD,hrep⟩ :=
    weighted S Z z 0 a h.num h.ht hz (Real.rpow_nonneg hJ.le _) hc (h.full hs) bound
  let L := (S.lam:ℝ)
  let X := L^2 * J
  have hL : 0 ≤ L := S.lam.2
  have hX : 0 ≤ X := by unfold X; positivity
  have hM : K.w557612 z a ≤ 2 * X * s := by
    have hz' : ∀ α, 0 ≤ z α ∧ z α ≤ 2 * J :=
      fun α => ⟨S.w261875 _ (hz α).1, (h.num.sizes _ (hz α).1).2⟩
    have hκ : S.κ ≤ 2 / 5 * L ^ 2 := h.num.w001460.2.1.trans h.num.w001460.2.2.2
    calc
      _ ≤ 2 * J * (((2:ℕ):ℝ) * S.κ) * s := (w444176.w541863 K z a hz').2
      _ ≤ 2 * J * (2 * (2 / 5 * L ^ 2)) * s := by push_cast; gcongr
      _ = 8 / 5 * X * s := by unfold X; ring
      _ ≤ 2 * X * s := by gcongr; norm_num
  have hy : d.D y ≤ J ^ (34 / 20 : ℝ) :=
    hD.trans (h.coarse hs (hM.trans (mul_le_mul_of_nonneg_left hs (by positivity))))
  have row (p : ℕ) (err : 4*s/t^3+(1+s)/t^4 ≤ 1/(Q:ℝ)^p) :
      K.w876224 Z a y (K.w717789 p) 100 1 := by
    refine ⟨⟨fin, rnk.mono ?_, ?_⟩, ?_⟩
    · rw [one_mul]
      exact Nat.floor_le_floor (pow_le_pow_right₀ ht (by decide : 59 ≤ 65))
    · change d.D y ≤ ((1 : ℕ) : ℝ) * J ^ 2
      rw [Nat.cast_one, one_mul, ← Real.rpow_two]
      exact hy.trans (Real.rpow_le_rpow_of_exponent_le hJ₁ (by norm_num))
    · refine w982958.w260491 S Z _ y _ _ _ _ _ _ hrep ?_ ?_ ?_
      · rw [← Finset.sum_div, ← mul_div_assoc]
        calc L * (4 * s / t ^ 3 + (1 + s) / t ^ 4) ≤ L * (1 / (Q : ℝ) ^ p) :=
              mul_le_mul_of_nonneg_left err hL
          _ = L / (Q : ℝ) ^ p := mul_one_div L _
      · change ((100 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ)
        have h100 : ((100:ℕ):ℝ) ≤ J ^ (1 / 6 : ℝ) := calc
          _ ≤ t := by norm_num; linarith only [h.huge]
          _ ≤ J ^ (1/20:ℝ) := by simpa using h.pow_root (by decide : 1 ≤ 7)
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hJ₁ (by norm_num)
        refine (mul_le_mul_of_nonneg_right h100 (Real.rpow_nonneg hJ.le _)).trans_eq ?_
        rw [← Real.rpow_add hJ]; norm_num
      · change J ^ 5 ≤ ((1 : ℕ) : ℝ) * J ^ 6
        rw [Nat.cast_one, one_mul]
        exact pow_le_pow_right₀ hJ₁ (by decide)
  refine ⟨y, ⟨rnk,hy⟩,row 12 (h.error hsum),?_⟩
  · intro hsmall
    refine ⟨row 34 (h.small_error hsmall),?_⟩
    have hM' : K.w557612 z a ≤ 212 * X := calc
      _ ≤ 2 * X * 106 := hM.trans (mul_le_mul_of_nonneg_left hsmall (by positivity))
      _ = 212 * X := by ring
    calc
      d.D y ≤ K.w557612 z a + X / (Q:ℝ)^9 := hD.trans (h.fine hlarge hsmall hX hM')
      _ = K.w557612 z a + L / (Q:ℝ)^9 * L * J := by unfold X; ring

end Parameters

end ErdosWoods.Three.Levels
