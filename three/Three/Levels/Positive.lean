import Three.Levels.NodeBounds
import P.M44105

/-!
# Translation on the positive half-line

Adapted from P.M44105. The error paid in the prime-power bound fits
into λ / Q^60 because the input rank is at most t^43.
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


open private w414485 from P.M44105

include h

theorem sqrt_error :
    let K := frame S J t Q
    2 + √(12 * (K.ρ₀ : ℝ) + 8) ≤ K.w717789 60 := by
  have ht := h.ht.one
  have ht0 := h.ht.pos
  have h63 : 1 ≤ t ^ 30 := one_le_pow₀ ht
  have h126 : 1 ≤ t ^ 60 := one_le_pow₀ ht
  have hρ : ((frame S J t Q).ρ₀ : ℝ) ≤ t ^ 60 := (Nat.floor_le (pow_nonneg h.ht.pos.le 43)).trans (pow_le_pow_right₀ h.ht.one (by decide))
  have hs : √(12 * ((frame S J t Q).ρ₀ : ℝ) + 8) ≤ 5 * t ^ 30 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, ← pow_mul]
    norm_num
    linarith only [hρ, h126, pow_le_pow_right₀ ht (by decide : 60 ≤ 60)]
  change _ ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60
  have hQ := h.q100
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ 7 * t ^ 30 * (Q : ℝ) ^ 60 :=
      mul_le_mul_of_nonneg_right (by linarith only [h63, hs]) (by positivity)
    _ = t ^ 30 * (7 * (Q : ℝ) ^ 60) := by ring
    _ ≤ t ^ 30 * t ^ 6 := mul_le_mul_of_nonneg_left h.seven (by positivity)
    _ ≤ _ := by rw [← pow_add]; exact (pow_le_pow_right₀ ht (by decide : 30+6 ≤ 40)).trans h.lam

theorem positive (hN : Decoupled.ValidBase (frame S J t Q)) :
    (frame S J t Q).w007501 := by
  obtain ⟨-, -, w273730, -, w674138, -, -, w878374, -⟩ := w466854.w855664
  obtain ⟨-, -, -, -, -, -, -, -, -, -, w546358, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w946861,
    -⟩ := w982958.w485728
  obtain ⟨-, -, -, -, -, -, -, w645205, -, -, -, -, w644084, -⟩ := w464206
  set K := frame S J t Q
  have hJ1 : (1 : ℝ) ≤ J := hN.w388164
  have hρ : (K.ρ₀ : ℝ) ≤ t ^ 43 := (Nat.floor_le (pow_nonneg h.ht.pos.le 43)).trans (pow_le_pow_right₀ h.ht.one (by decide))
  have ht20 : 20 ≤ t := by linarith only [h.huge]
  have hJ20 : 20 ≤ J := by linarith only [h.height]
  have w053627 : 2 ≤ K.k := hN.nodes.1
  have w306636 : 0 < K.k := by omega
  have hk8 : (K.k : ℝ) ≤ t ^ 6 := h.count.trans (pow_le_pow_right₀ h.ht.one (by decide))
  have w578897 : (1 : ℝ) ≤ K.k := by exact_mod_cast w306636
  intro σ _ _ Z z α γ a y w660186
  have hfin : A.w152852 y := w660186.rep.1.1
  obtain ⟨F⟩ := w273730 Z z α γ y K.ρ₀ K.k K.k (fun v : Fin K.k => -((v : ℕ) : ℤ) - 1) 0 w660186.w024166
    w660186.ne (fun v w e => Fin.ext (by simpa using e))
    (fun v => by have := v.isLt; rw [abs_le]; constructor <;> omega) w306636 hfin w660186.w456294.1
  have w112801 : ∀ u : ℕ, F.v732368 ((u : ℤ), 1) := fun u =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by dsimp only; omega⟩
  have hsum : ∑ x, (a x : ℝ) ≤ t ^ 3 :=
    w660186.sum_le.trans h.q28
  have hnum := fun (u : ℕ) (hu : (u : ℝ) ≤ Real.exp J) =>
    nodeStep F S J t a _ _ _ ((u : ℤ), 1) h.num ht20 hJ20 h.root_twice h.tall (by decide)
      w660186.ne w660186.w024166.1 hfin w660186.rep.2 hsum w660186.w903596
      ⟨w306636, h.count⟩ hk8 hρ w660186.w456294.2 (w112801 u) (by
        simp only [w357961.ht, Int.natAbs_natCast, Int.natAbs_one, Nat.cast_max, Nat.cast_one]
        rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_right _ _))]
        exact max_le (hu.trans (Real.exp_le_exp.2 (by linarith))) (Real.one_le_exp (by linarith)))
  refine ⟨fun u => F.v368323 ((u : ℤ), 1), fun u hu => ?_, ?_⟩
  · have w328243 : z γ - z α ≤ -t ^ 2 := by
      have := w660186.w938749
      change z γ + t ^ 2 ≤ z α at this
      linarith
    have hπ : (K.k : ℝ) * Real.exp (z γ - z α) ≤ K.π := h.angle w328243
    obtain ⟨-, hD, -, hrep⟩ := hnum u hu
    have fib := w674138 F S ((u : ℤ), 1) hfin (w112801 u)
    have w534835 := w946861 S _ _ _ _ _ _ (K.k : ℝ≥0) hrep
    rw [smul_inv_smul₀ (by exact_mod_cast w306636.ne' : (K.k : ℝ≥0) ≠ 0)] at w534835
    refine ⟨⟨fib.1, fib.2.1.mono (by have := hN.nodes.2.1; omega), hD.trans ?_⟩, ?_⟩
    · change J ^ 2 ≤ ((2 : ℕ) : ℝ) * J ^ 2
      push_cast
      nlinarith [sq_nonneg J]
    · refine w546358 S _ _ _ _ _ _ _ _ _ w534835 ?_ ?_ ?_
      · rw [NNReal.coe_natCast]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have a1 : K.rowRadius 33 + 1 + (S.lam:ℝ) * √(((2:ℕ):ℝ) / K.k) ≤ 2*K.rowRadius 33 :=
          h.node_precision hN
        have a2 : K.rowRadius 33 ≤ K.rowRadius 11 := hN.radius_mono (by decide)
        linarith only [a1,a2]
      · push_cast
        linarith
      · change ((1 : ℕ) : ℝ) * J ^ 6 + J ^ 5 ≤ ((2 : ℕ) : ℝ) * J ^ 6
        push_cast
        linarith [pow_le_pow_right₀ hJ1 (by norm_num : 5 ≤ 6)]
  · obtain ⟨τ₀, w551961, w441409, w408700⟩ := w878374 F S hfin w053627 fun v => by omega
    have w446516 : F.w247197 S ≤ J ^ (31/16 : ℝ) := (hnum 0 (by simpa using (Real.exp_pos J).le)).1
    have w892596 := w644084 S τ₀ (J ^ (31/16 : ℝ)) 1 w551961 one_pos fun s => (w441409 s).trans w446516
    have hμ : 2 * J ^ (31/16 : ℝ) / 1 ≤ K.μ := by
      have h1 : J ^ (31/16 : ℝ) ≤ J ^ 2 := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
      have h2 : (2 : ℝ) ≤ J ^ 4 :=
        le_trans (by linarith only [hJ20]) (le_self_pow₀ hJ1 (by norm_num))
      change _ ≤ J ^ 6
      rw [div_one, show J ^ 6 = J ^ 2 * J ^ 4 by ring]
      nlinarith [sq_nonneg J]
    have hX : w225675 (F.v368323 (0, 1)).w219048 / K.k ≤ K.ρ₀ := by
      rw [div_le_iff₀ (by positivity)]
      have := w339620.w257955 (w674138 F S (0, 1) hfin (w112801 0)).2.1
      push_cast at this
      linarith
    refine w645205 S _ _ _ _ w892596 hμ fun q _ hq m => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have w573381 : padicValInt (q : ℕ) (((q : ℕ) ^ m : ℕ) : ℤ) = m := by
        have := Fact.mk q.2
        rw [padicValInt.of_nat, padicValNat.prime_pow]
      have hs := w408700 q ((q : ℕ) ^ m) (pow_pos q.2.pos m)
      simp only [w573381, NNReal.coe_natCast] at hs
      exact hs.trans (w414485 (Nat.one_le_cast.2 hm) w578897 hX (Nat.cast_nonneg _) hq h.sqrt_error)

end Parameters

end ErdosWoods.Three.Levels
