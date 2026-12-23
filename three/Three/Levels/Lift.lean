import Three.Levels.Context

/-!
# Simultaneous choice at the reduced height

Adapted from P.M15264 in Project 11. The largest power to be
multiplied by 16 is 2b+14. Reducing the required height to t^(2b+18)
leaves both the total error and the distance bound unchanged.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Levels
open w357961 w357961.w075803 w903466
open w357961.w075803.w700974 hiding v066965 w682037 w556548 w927159 w394330
open w439130 w439130.E w439130.E.w790156
open w439130.E.w790156.w178017

theorem choose : CanChoose := by
  intro A d n W j z hz hz'
  have hB := W.scales
  have w739633 : (20 : ℝ) ≤ W.t := by
    have := hB.w959163.2.1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hsq : W.t ^ 2 = W.t * W.t := sq _
  have w039145 := mul_le_mul_of_nonneg_right hB.w959163.1 (by linarith : (0 : ℝ) ≤ W.t)
  have hC : (W.C : ℝ) * W.t ≤ z := by linarith
  have w632629 : (0 : ℝ) ≤ W.J := by linarith [hB.w310904]
  have w333658 : 0 ≤ z := by nlinarith
  exact W.w647818.combine W.hA j hC hz' (w080701.w355114 w632629 w333658 0)

theorem absorb {t J : ℝ} {b : ℕ} (ht : 20 ≤ t) (hpb : t ^ (2 * b + 18) ≤ J) (k : ℕ)
    (hk : k + 4 ≤ 2 * b + 18) : 16 * t ^ k ≤ J := by
  have w306891 : (16 : ℝ) ≤ t ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 20) ht 4
    norm_num at this
    linarith
  calc 16 * t ^ k ≤ t ^ 4 * t ^ k := mul_le_mul_of_nonneg_right w306891 (by positivity)
    _ = t ^ (k + 4) := by ring
    _ ≤ t ^ (2 * b + 18) := pow_le_pow_right₀ (by linarith) hk
    _ ≤ J := hpb

theorem cost {t J κ z c₀ x : ℝ} {b C : ℕ} (ht : 100 ≤ t) (_hb : 20 ≤ b) (w513829 : 20 ≤ J) (w333658 : 0 ≤ z)
    (hz : z ≤ 2 * J) (w336326 : 0 ≤ κ) (hκ : κ ≤ 2 * t ^ 2 * t ^ (2 * b)) (hx0 : 0 ≤ x) (hx : x + 1 ≤ t)
    (hc0 : c₀ ≤ t ^ 2) (w357838 : t ^ 4 * t ^ C ≤ t ^ b * J) (hpb : t ^ (2 * b + 18) ≤ J) :
    (1 + 100 / t) * (x + 1) * κ * z + 2 * t ^ 2 * (t ^ b * t ^ C / 4 + 2 * c₀ * (t ^ (b + 5)) ^ 2) ≤ J ^ 2 := by
  have h3 : 100 / t ≤ 1 := (div_le_one (by linarith)).mpr ht
  have e1 : (1 + 100 / t) * (x + 1) ≤ 2 * t :=
    mul_le_mul (by linarith) hx (by positivity) (by norm_num)
  have e2 := mul_le_mul e1 hκ w336326 (by positivity)
  have w694113 := mul_le_mul e2 hz w333658 (by positivity)
  have w033666 : t ^ b * t ^ C / 4 ≤ t ^ (2*b) * J := by
    have hv : t ^ C ≤ t ^ b * J :=
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith : 1 ≤ t))).trans w357838
    refine le_trans (show t ^ b * t ^ C / 4 ≤ t ^ b * t ^ C by
      linarith only [show 0 ≤ t ^ b * t ^ C by positivity]) ?_
    exact (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ t^b)).trans_eq (by ring)
  have w574061 : 2 * c₀ * (t ^ (b + 5)) ^ 2 ≤ 2 * t ^ 2 * (t ^ (b + 5)) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have w727708 : 2 * t ^ 2 * (t ^ b * t ^ C / 4 + 2 * c₀ * (t ^ (b + 5)) ^ 2) ≤
      2 * t ^ 2 * (t ^ (2*b) * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) :=
    mul_le_mul_of_nonneg_left (add_le_add w033666 w574061) (by positivity)
  have w674330 : 2 * t * (2 * t ^ 2 * t ^ (2 * b)) * (2 * J) = 8 * t ^ (2 * b + 3) * J := by ring
  have w399631 : 2 * t ^ 2 * (t ^ (2*b) * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) =
      2 * t ^ (2*b + 2) * J + 4 * t ^ (2 * b + 14) := by ring
  have w632629 : (0 : ℝ) ≤ J := by linarith
  have w456038 := mul_le_mul_of_nonneg_right (absorb (le_trans (by norm_num) ht) hpb (2 * b + 3) (by omega)) w632629
  have w475049 := mul_le_mul_of_nonneg_right (absorb (le_trans (by norm_num) ht) hpb (2*b + 2) (by omega)) w632629
  have w303567 := absorb (le_trans (by norm_num) ht) hpb (2 * b + 14) (by omega)
  have w303204 : 4 * J ≤ J ^ 2 := by nlinarith
  have hsq : J ^ 2 = J * J := sq J
  linarith

theorem tail {t J e : ℝ} {b : ℕ} (ht : 20 ≤ t) (hb : 20 ≤ b) (hpb : t ^ (2 * b + 18) ≤ J)
    (he0 : 0 ≤ e) (he : e ≤ J⁻¹ ^ 2) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √(8 * t ^ (b + 5) * e)) ≤ 2 * t ^ 2 * (3 + 2 * t ^ (b - 5)) := by
  have w846707 : 0 < t := by linarith
  have w957859 : t ^ b * (2 * t⁻¹ ^ 5) = 2 * t ^ (b - 5) := by
    have : t ^ b = t ^ (b - 5) * t ^ 5 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [this]
    field_simp
  have w824431 := absorb (le_trans (by norm_num) ht) hpb (b + 5) (by omega)
  have hp1 : (1 : ℝ) ≤ t ^ (b + 5) := one_le_pow₀ (by linarith)
  have w513829 : 1 ≤ J := by linarith
  have w303204 : J ≤ J ^ 2 := by nlinarith
  have hJ2 : 8 * t ^ (b + 5) ≤ J ^ 2 := by linarith
  have hs : 8 * t ^ (b + 5) * e ≤ 1 := by
    calc 8 * t ^ (b + 5) * e ≤ J ^ 2 * J⁻¹ ^ 2 := mul_le_mul hJ2 he he0 (by positivity)
      _ = 1 := by field_simp
  have w896916 : √(8 * t ^ (b + 5) * e) ≤ 1 := (Real.sqrt_le_sqrt hs).trans_eq Real.sqrt_one
  rw [w957859]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

open Classical in
theorem simultaneous : Simultaneous := by
  intro w676101 A d n W j z hz hz'
  obtain ⟨y, w757149, err, ⟨fin, w501155⟩, sl⟩ := w676101 W j z hz hz'
  have hB := W.scales
  simp only [Lift.w676101, Lift.w513643, Lift.w302694, Lift.w690414]
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have w579674 : (20 : ℝ) ≤ W.t := by linarith [hB.w959163.2.1]
  have w632629 : 0 < W.J := by linarith [hB.w310904]
  have w333658 : 0 ≤ z := by nlinarith
  have hκ : 0 ≤ w927159 W.t W.Λ ∧ w927159 W.t W.Λ ≤ 2 * W.t ^ 2 * W.t ^ (2 * W.b) :=
    w798658 (by linarith) (w684300 W.w647818.w865349) W.w647818.mem W.w647818.card
  have hj : ((j : ℕ) : ℝ) + 1 ≤ W.t := by
    have : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    linarith [hB.w959163.2.1]
  have hH := cost (by linarith only [hB.w959163.2.1,w143865]) hB.w376248 hB.w310904 w333658 hz' hκ.1 hκ.2 (Nat.cast_nonneg _) hj hB.w959163.2.2
    hB.allowance hB.w845750
  have hD := d.w285291 fin
  have hsum : ∑ P ∈ w403962.w515762 W.J, err P * Real.log ((P : ℕ) : ℝ) ≤ W.J ^ 2 := by
    linarith [sl.height (w403962.w515762 W.J)]
  have hM2 := w851107 w632629 (w385207 (w403962.w515762 W.J) err sl.w354834 (ε := W.J⁻¹ ^ 2) hsum)
  have hB1 : (((w403962.w515762 W.J).filter fun P : Nat.Primes => P.1 ∈ w757149).card : ℝ) ≤ w757149.card := by
    have hsub : ((w403962.w515762 W.J).filter fun P : Nat.Primes => P.1 ∈ w757149).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        w757149 := by
      intro x hx
      obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 hx
      exact (Finset.mem_filter.1 hP).2
    exact_mod_cast (Finset.card_map _).symm.trans_le (Finset.card_le_card hsub)
  refine ⟨y, (w403962.w515762 W.J).filter fun P => P.1 ∈ w757149 ∨ W.J⁻¹ ^ 2 < err P, fin, w501155, ?_, ?_, ?_⟩
  · have h0 := sl.height ∅
    rw [Finset.sum_empty, add_zero] at h0
    have w087246 : W.t ^ W.b * W.t ^ W.C = W.t ^ (W.b + W.C) := by ring
    have w105579 : (W.t ^ (W.b + 5)) ^ 2 = W.t ^ (2 * W.b + 10) := by ring
    rw [w087246, w105579] at h0
    exact h0
  · have hsub : ((w403962.w515762 W.J).filter fun P => P.1 ∈ w757149 ∨ W.J⁻¹ ^ 2 < err P) ⊆
        ((w403962.w515762 W.J).filter fun P : Nat.Primes => P.1 ∈ w757149) ∪ ((w403962.w515762 W.J).filter fun P => W.J⁻¹ ^ 2 < err P) := by
      intro P hP
      rw [Finset.mem_filter] at hP
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hP.2 with h | h
      · exact Or.inl ⟨hP.1, h⟩
      · exact Or.inr ⟨hP.1, h⟩
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc' : (((w403962.w515762 W.J).filter fun P => P.1 ∈ w757149 ∨ W.J⁻¹ ^ 2 < err P).card : ℝ) ≤
        (((w403962.w515762 W.J).filter fun P : Nat.Primes => P.1 ∈ w757149).card : ℝ) +
          (((w403962.w515762 W.J).filter fun P => W.J⁻¹ ^ 2 < err P).card : ℝ) := by exact_mod_cast hc
    linarith [sl.w057403]
  · intro P hP w982678
    have hnot : ¬ (P.1 ∈ w757149 ∨ W.J⁻¹ ^ 2 < err P) := fun h => w982678 (Finset.mem_filter.2 ⟨hP, h⟩)
    push Not at hnot
    have w903072 := Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_subtype.1 hP)).1
    have h1 : W.J ^ 10 ≤ ((P : ℕ) : ℝ) := Nat.ceil_le.1 w903072.1
    have h2 : ((P : ℕ) : ℝ) ≤ 2 * W.J ^ 10 := (Nat.le_floor_iff (by positivity)).1 w903072.2
    have : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    obtain ⟨E, w904687, w655835⟩ := w651118 z ((P : ℕ) ^ n)
    have w441161 := (w655835 w333658).trans (w902308 hB.w310904 hB.w115411 (by linarith only [hB.w959163.2.1]) hz h2)
    refine ⟨E, by unfold w403962.w239044; exact ⟨w904687, w441161⟩, ?_⟩
    exact (sl.red P h1 h2 hnot.1 E w904687 w441161).trans
      (tail w579674 hB.w376248 hB.w845750 (sl.w354834 P) hnot.2)

end ErdosWoods.Three.Levels
