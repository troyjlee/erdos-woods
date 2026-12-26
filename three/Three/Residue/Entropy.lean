import Three.Residue.Local

/-!
# Entropy and residue-place cardinalities

A tangent bound at J⁻³ reduces the entropy requirement to 1280 λ⁴ ≤ J².
This gives a simultaneous bound on all the elementary
distance costs from Project 11, M84917 and M88361.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators

open Filter Topology MeasureTheory w181844
namespace Window
variable [v080436] {s : Sc} (h : Window s)
include h

theorem entropy {τ N : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ s.J⁻¹ ^ 3) (hN : N ≤ s.J) :
    √(Real.binEntropy τ + τ * N) ≤ s.w109547 2 / 16 := by
  have w513829 : 1 ≤ s.J := by linarith only [h.large]
  have hl := h.positive
  have w632629 : 0 < s.J := by linarith
  have wJ : 2 ≤ s.J := h.large
  have md : Real.binEntropy τ ≤ 4 * s.J⁻¹ ^ 2 := by
    rcases h0.eq_or_lt with h0 | h0
    · rw [← h0,Real.binEntropy_zero]
      positivity
    have hp : 0 < 1 - τ := by
      have t := pow_lt_one₀ (by positivity : 0 ≤ s.J⁻¹) (inv_lt_one_of_one_lt₀ (by linarith : 1 < s.J))
        (by decide : (3:ℕ) ≠ 0)
      linarith
    have first : τ * Real.log τ⁻¹ ≤ s.J⁻¹^3 - τ + 3 * τ * Real.log s.J := by
      have e := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
        (by positivity : 0 < s.J⁻¹^3 * τ⁻¹)) h0.le
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,Real.log_inv] at e
      push_cast at e
      linarith only [e,show τ * (s.J⁻¹^3 * τ⁻¹) = s.J⁻¹^3 by field_simp]
    have snd : (1-τ) * Real.log (1-τ)⁻¹ ≤ τ := by
      refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hp)) hp.le).trans_eq ?_
      rw [mul_sub, mul_inv_cancel₀ hp.ne']
      ring
    have q := mul_le_mul (Real.log_le_self w632629.le) hτ h0.le w632629.le
    have e : s.J * s.J⁻¹^3 = s.J⁻¹^2 := by field_simp
    unfold Real.binEntropy
    linarith only [first,snd,q,e,le_mul_of_one_le_left (by positivity : 0 ≤ s.J⁻¹^3) w513829]
  have nxt : τ * N ≤ s.J⁻¹ ^ 2 := by
    exact ((mul_le_mul_of_nonneg_left hN h0).trans
      (mul_le_mul_of_nonneg_right hτ w632629.le)).trans_eq (by field_simp)
  refine Real.sqrt_le_iff.2 ⟨div_nonneg (h.tiny 2).le (by norm_num), ?_⟩
  refine (show Real.binEntropy τ + τ * N ≤ 5 * s.J⁻¹^2 by linarith only [md,nxt]).trans ?_
  rw [Sc.w109547]
  field_simp
  have q := pow_le_pow_left₀ (by have := h.pos; positivity) h.parent21 2
  have t : 1280 ≤ (v594492 s) ^ 42 := le_trans (by linarith only [h.big]) (le_self_pow₀ h.one (by decide))
  linarith only [q,mul_le_mul_of_nonneg_left t (pow_nonneg hl.le 4)]

theorem entropy_step {τ N : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ s.J⁻¹ ^ 3) (hN : N ≤ s.J) :
    8 * √(Real.binEntropy τ + τ * N) ≤ s.w109547 1 := by
  have hl : 8 ≤ s.lam := by linarith only [h.tl,h.big]
  exact (mul_le_mul_of_nonneg_left (h.entropy h0 hτ hN) (by norm_num : (0:ℝ) ≤ 8)).trans
    (le_trans (by linarith only [h.tiny 2] : 8 * (s.w109547 2 / 16) ≤ 8 * s.w109547 2)
      (h.step hl 1))

theorem proxy : w927159 s ≤ s.w109547 2 / 16 :=
  h.entropy (by have := h.size.Jpos; positivity) le_rfl le_rfl

theorem cap : 16 * s.lam ^ 2 * w927159 s ≤ 1 := by
  have lp := h.positive
  refine (mul_le_mul_of_nonneg_left h.proxy (show 0 ≤ 16 * s.lam ^ 2 by positivity)).trans ?_
  rw [Sc.w109547, inv_pow]
  field_simp
  exact le_rfl

theorem budget (p : w353565 10 s.J) : w181769.v037641 s 2 10 p.1 := by
  have w513829 : 10 ≤ s.J := by linarith only [h.big,h.size.tJ]
  have ht := h.ord
  have w326185 := h.tl
  have w308795 := h.lJ
  have hn : (2:ℝ) + 1 ≤ v594492 s := by linarith only [h.big]
  have hsq : v594492 s ^ 2 ≤ s.lam := h.room (by decide)
  have w976504 : s.w637976 2 10 ≤ ((2:ℝ) + 4) * 10 * v594492 s + 21 * v594492 s :=
    by linarith only [h.pos, show s.w637976 2 10 ≤ 10 * v594492 s from h.base.2.1]
  have hbase := h.base.2.2
  have w463900 := (h.absorb (show (2 * (2:ℝ) + 52) * ((2+4)*10+21) ≤ v594492 s
    by linarith only [h.big]) (show 1 < 50 by decide)).trans h.lJ
  rw [pow_one] at w463900
  have hc : ((2:ℝ) + 4) * 10 + 21 ≤ v594492 s := by linarith only [h.big]
  set b : ℝ := (s.v929462 2 10 : ℝ) with hb
  set A := 2 * s.J ^ 10 with hA
  have hp : ((p.1 : ℕ) : ℝ) ≤ A := p.2.2
  have hp1 : 1 ≤ (p.1 : ℕ) := p.1.2.one_le
  have hA2 : 2 ≤ A := by linarith [one_le_pow₀ (n := 10) (by linarith : 1 ≤ s.J)]
  have w697661 : 10 * s.J ^ 5 ≤ s.J ^ 20 :=
    calc 10 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = s.J ^ 6 := by ring
      _ ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJ1 : 1 ≤ s.J ^ 5 := one_le_pow₀ (by linarith)
  have hb1 : 10 * s.J ^ 5 ≤ b :=
    w697661.trans ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))).trans hbase)
  have hb2 : 2 * ((p.1 : ℕ) : ℝ) ^ (2 + 1) * s.J ^ 5 ≤ b :=
    calc 2 * ((p.1 : ℕ) : ℝ) ^ (2 + 1) * s.J ^ 5 ≤ (A * A) * A ^ (2 + 1) * s.J ^ 20 := by
          gcongr <;> nlinarith
      _ = A ^ (2 + 3) * s.J ^ 20 := by ring
      _ ≤ b := hbase
  have w240261 : ∀ k, (s.v115716 2 10 k : ℝ) = b ^ k + 2 := fun k => by simp [Sc.v115716, hb]
  have w051119 : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ (by linarith)
  refine ⟨w513829, ht, hn, w326185, by linarith, h.cap, fun k hk => ?_, ?_, fun k => ?_, fun k => ?_, hp1⟩
  · have hk' : (k : ℝ) + 1 ≤ 2 * 2 + 52 := by exact_mod_cast (by omega : k + 1 ≤ 2 * 2 + 52)
    calc Real.log (s.v115716 2 10 k) ≤ Real.log (b ^ (k + 1)) :=
          Real.log_le_log (by rw [w240261]; positivity) (by rw [w240261, pow_succ]; nlinarith [w051119 k])
      _ = (k + 1) * s.w637976 2 10 := by rw [Real.log_pow, Sc.w637976]; push_cast; rfl
      _ ≤ (2 * 2 + 52) * (((2 + 4) * 10 + 21) * (v594492 s)) := by
          gcongr <;> linarith [show 20 ≤ s.w637976 2 10 from h.base.1]
      _ ≤ s.J := by linarith
  · have hP : ((p.1 : ℕ) : ℝ) ^ 2 ≤ b :=
      calc ((p.1 : ℕ) : ℝ) ^ 2 ≤ ((p.1 : ℕ) : ℝ) ^ (2 + 1) := pow_le_pow_right₀ (by exact_mod_cast hp1) (by omega)
        _ ≤ b := by nlinarith [pow_pos (show (0 : ℝ) < (p.1 : ℕ) by exact_mod_cast hp1) (2 + 1)]
    calc Real.log ((p.1 : ℕ) ^ 2 : ℕ) ≤ s.w637976 2 10 :=
          Real.log_le_log (by positivity) (by rwa [Nat.cast_pow])
      _ ≤ (v594492 s) ^ 2 := by nlinarith
  · rw [w240261, w240261, pow_succ b]
    nlinarith [w051119 k, mul_le_mul_of_nonneg_left hb1 (zero_le_one.trans (w051119 k))]
  · rw [w240261, pow_succ b]
    nlinarith [w051119 k]

end Window
end ErdosWoods.Three.Residue
