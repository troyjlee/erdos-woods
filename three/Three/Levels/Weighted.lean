import Three.Levels.Entropy
import Three.Levels.Frame
import P.M81101

/-!
# A weighted elementary lift at length two

This is the second conclusion of P.M81101, adapted from P.M87778.
The rank is bounded by t^61. The rank budget is J^(8/20)
for the unshifted and shifted rows alike.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Levels
open w357961 w357961.w075803 w903466
open w403962 w403962.w816080

variable {A : v746865} {d : v622112 A}

open w403962.w982958
open private w547209 w957093 w603958 w519641 w151716 w266498 from P.M87778

/-- Bound the product of the support size and the total mass directly.
This avoids rounding the weight and the number of rows up to powers of t separately. -/
private theorem supportRank {K ρ b : ℕ} {t w : ℝ} (ht : 20 ≤ t) (hK : (K : ℝ) ≤ t)
    (hw : 0 ≤ w) (hKw : (K : ℝ) * w ≤ t ^ 2)
    (hρ : (ρ : ℝ) ≤ t ^ (b + 5)) : ((K * (⌈w * ρ⌉₊ + 1) : ℕ) : ℝ) ≤ t ^ (b + 8) := by
  have ht0 : 0 ≤ t := by linarith
  have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ w * (ρ : ℝ))
  have h7 : t ≤ t ^ (b + 7) := le_self_pow₀ (by linarith) (by omega)
  push_cast
  calc (K : ℝ) * (⌈w * ρ⌉₊ + 1) ≤ K * (w * (ρ : ℝ) + 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ = (K * w) * ρ + 2 * K := by ring
    _ ≤ t^2 * t^(b+5) + 2*t := by gcongr
    _ = t ^ (b + 7) + 2 * t := by ring
    _ ≤ t ^ (b + 8) := by
        nlinarith [show t ^ (b + 8) = t * t ^ (b + 7) by ring, pow_nonneg ht0 (b + 7)]

theorem rank_bound {J t : ℝ} (h : Residue.Flight J t) :
    t ^ 61 ≤ J ^ (8 / 20 : ℝ) := by
  have ht := h.pos
  apply le_of_pow_le_pow_left₀ (by decide : (20:ℕ) ≠ 0) (Real.rpow_nonneg h.Jpos.le _)
  rw [← Real.rpow_mul_natCast h.Jpos.le, show (8/20:ℝ) * (20:ℕ) = (↑(8:ℕ):ℝ) by norm_num,
    Real.rpow_natCast]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h.height 8)
  rw [← pow_mul, ← pow_mul]
  exact pow_le_pow_right₀ h.one (by decide)

theorem weighted (S : w361980 d 2) {σ : Type} [Fintype σ] [DecidableEq σ]
    {J t : ℝ} (Z : σ → w226370) (z : σ → ℝ) (π : ℝ) (a : σ × Fin 2 → ℝ≥0)
    (hN : w222001 S 53 J t) (ht : Residue.Flight J t)
    (hz : ∀ α, z α ∈ S.sizes ∧ w301791 (Z α) (z α) π) (hπ : π ≤ J ^ (-1 / 2 : ℝ))
    (hcard : (Fintype.card σ : ℝ) * 2 ≤ t) (ha : ∑ x, (a x : ℝ) ≤ t ^ 3)
    (hcost : (Fintype.card σ : ℝ) * 2 * ∑ x, (a x : ℝ) ≤ t ^ 2) :
    ∃ y, A.w152852 y ∧ w904492.w327685 y ⌊t ^ 61⌋₊ ∧ (expanded S J).w623600 y ∧
      d.D y ≤ (1 + 3 / √t) * ∑ α,
          v296260 2 S.κ (fun j => a (α, j)) * z α + (S.lam : ℝ) ^ 2 * J / t ^ 13 ∧
      w660772 S Z a y (S.lam * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + ∑ x, (a x : ℝ)) / t ^ 4))
        (J ^ (-1 / 3 : ℝ)) (J ^ 5) := by
  have w579674 : 20 ≤ t := le_trans (by norm_num) ht.huge
  obtain ⟨-, w472331⟩ := trace_entropy S hN ht (le_trans (by norm_num) ht.huge)
  have w038255 := ht.one
  have w064040 {k l : ℕ} (h : k ≤ l) : t ^ k ≤ t ^ l := pow_le_pow_right₀ w038255 h
  have w022844 : 400 ≤ J := (le_trans (by norm_num) ht.huge).trans ht.tJ
  have w632629 := ht.Jpos
  have ha0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun x _ => (a x).2
  have hK' : (Fintype.card (σ × Fin 2) : ℝ) ≤ t := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; exact hcard
  have hK := hK'.trans (le_self_pow₀ w038255 (show 7 ≠ 0 by decide))
  set L : ℝ := (S.lam : ℝ) with w842274
  have w831488 : t ^ 53 ≤ L := by rw [w842274, hN.lam]; exact Nat.le_ceil _
  have hL2 : L ≤ t ^ 53 + 1 := by
    rw [w842274, hN.lam]; exact (Nat.ceil_lt_add_one (by positivity)).le
  let w := ∑ x, (a x : ℝ)
  have hr (x) : ⌈(a x : ℝ) * S.w854715⌉₊ + 1 ≤ ⌈w * (S.w854715 : ℝ)⌉₊ + 1 := by
    have hax : (a x : ℝ) ≤ w :=
      Finset.single_le_sum (fun y _ => (a y).2) (Finset.mem_univ x)
    gcongr
  have hKr := supportRank w579674 hK' ha0 (by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; exact hcost) hN.w854715
  have w907243 : Fintype.card (σ × Fin 2) * (⌈w * (S.w854715 : ℝ)⌉₊ + 1) ≤
      (expanded S J).w128037 :=
    (Nat.le_floor (hKr.trans (rank_bound ht))).trans (le_max_right _ _)
  have hJ1 : 1 ≤ J := ht.one.trans ht.tJ
  have hR : ((expanded S J).w128037 : ℝ) ≤ J ^ (8 / 20 : ℝ) := by
    unfold expanded
    dsimp only
    rw [hN.w128037, max_eq_right]
    · exact Nat.floor_le (Real.rpow_nonneg w632629.le _)
    · exact Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num))
  have w037866 : ((expanded S J).w128037 : ℝ) ^ 2 ≤ J := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hR 2).trans ?_
    rw [←Real.rpow_mul_natCast w632629.le]
    simpa using Real.rpow_le_rpow_of_exponent_le hJ1
      (show (8/20:ℝ)*(2:ℕ) ≤ 1 by norm_num)
  have w592256 : (expanded S J).w675907 ≤ 3 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    change 8 * ((expanded S J).w128037 : ℝ) * S.η ≤ _
    have hRJ : ((expanded S J).w128037 : ℝ) ≤ J :=
      hR.trans (by simpa using (Real.rpow_le_rpow_of_exponent_le hJ1 (show (8/20:ℝ) ≤ 1 by norm_num)))
    rw [hN.η,inv_pow,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith only [hRJ,le_self_pow₀ hJ1 two_ne_zero,hJ1]
  obtain ⟨w914423, w216166⟩ := w547209 (J := J) (by linarith)
  have hπ' : max π 0 ≤ J ^ (-1 / 2 : ℝ) := max_le hπ (Real.rpow_nonneg w632629.le _)
  have w190203 : 0 ≤ S.w954447 + max π 0 + J ^ (-1 / 3 : ℝ) := by
    linarith [hN.w954447.1, le_max_right π 0, Real.rpow_nonneg w632629.le (-1 / 3 : ℝ)]
  have w094685 : S.w954447 + max π 0 + J ^ (-1 / 3 : ℝ) ≤ 2 * J ^ (-1 / 3 : ℝ) :=
      by linarith [hN.w954447.2]
  obtain ⟨y, w674138, w361177, hD, w188411⟩ := w458137 (expanded S J) Z z (max π 0)
    (J ^ (-1 / 3 : ℝ)) a _
    (fun α => ⟨(hz α).1, (hz α).2.1, (hz α).2.2.trans (le_max_left _ _)⟩) hr w907243 (w094685.trans w216166)
  have hsq : 3 ≤ √t := Real.le_sqrt_of_sq_le (by nlinarith)
  have hbound : w340560 (expanded S J) z a ≤
      (1 + 3 / √t) * ∑ α, v296260 2 S.κ (fun j => a (α, j)) * z α + L ^ 2 * J / t ^ 13 := by
    rw [w603958, show (expanded S J).w355152 = 3 / √t from hN.w355152, add_assoc]
    refine add_le_add le_rfl ?_
    exact w519641 w579674 ((w064040 (by decide : 20 ≤ 53)).trans w831488) w632629.le hN.w192396.2 ha0 ha
      (Nat.cast_nonneg _) hK hN.w888671 w037866
  have hM : ∑ α, v296260 2 S.κ (fun j => a (α, j)) * z α ≤
      t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
    rw [w957093]
    calc _ ≤ ∑ x : σ × Fin 2, (a x : ℝ) * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (a x).2
          have hj : ((x.2 : ℕ) : ℝ) + 1 ≤ t := by
            have : ((x.2 : ℕ) : ℝ) + 1 ≤ 2 := by exact_mod_cast x.2.isLt
            linarith only [this, w579674]
          have hzx := hN.sizes _ (hz x.1).1
          exact mul_le_mul (mul_le_mul hj (hN.w001460.2.1.trans hN.w001460.2.2.2) S.w963999
            (by linarith)) hzx.2 ((sq_nonneg t).trans hzx.1) (by positivity)
      _ ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
          rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right ha (by positivity)
  have hbound' : w340560 (expanded S J) z a ≤ J ^ 3 / 2 := by
    have w836084 : L ≤ 2 * t ^ 53 := by linarith [one_le_pow₀ (n := 53) w038255]
    have w531709 : (t ^ 53) ^ 2 * t ^ 7 ≤ J := by
      rw [← pow_mul, ← pow_add]; exact (w064040 (by decide : 53*2 + 7 ≤ 183)).trans ht.height
    exact hbound.trans (w151716 w579674 (by positivity) ((div_le_one (by linarith)).2 hsq) hM
      (by positivity) w836084 w531709 w022844)
  refine ⟨y, w674138, w361177.mono (Nat.le_floor hKr), ⟨w674138, w361177.mono w907243, ?_⟩,
    hD.trans hbound, w260491 (expanded S J) Z _ y _ _ _ _ _ _ w188411 ?_ le_rfl ?_⟩
  · change d.D y ≤ S.w710886
    rw [hN.w710886]; linarith [pow_pos w632629 3]
  ·
    rw [← Finset.sum_div]
    exact w266498 w579674 ((w064040 (by omega)).trans w831488) ha0 (Nat.cast_nonneg _) hK hN.w262189
      (w472331 _ w190203 w094685)
      w592256
  · rw [show (expanded S J).η = (J⁻¹)^2 from hN.η, div_eq_mul_inv, inv_pow, inv_inv]
    nlinarith [pow_pos w632629 2]

end ErdosWoods.Three.Levels
