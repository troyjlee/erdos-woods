import Three.Residue.Scale

/-!
# Clipping at fixed local scale

Adapt the moment and rounding arguments of Project 11, M10703 and
M90324. To make the tail small we compare λ^12 to exp(t) directly.
This removes the need to control λ^12 by J.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators

open Filter Topology MeasureTheory

namespace Window

private theorem clip_tail {r σ a : ℝ} (ht : (10:ℝ)^6 ≤ r) (ha : 0 < a) (hσ : 0 ≤ σ) (h : 13/10 * √r * σ ≤ a) :
    (2 * ⌈3*r/10⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈3*r/10⌉₊ ≤ Real.exp (-(3*r/10)) := by
  have hk : (⌈3*r/10⌉₊ : ℝ) ≤ 301/1000 * r := by linarith [Nat.ceil_lt_add_one (show 0 ≤ 3*r/10 by linarith)]
  have sq : (13/10 : ℝ)^2 * r * σ ^ 2 ≤ a ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt (by linarith)] at this
  have ratio : 2 * ⌈3*r/10⌉₊ * σ ^ 2 / a ^ 2 ≤ Real.exp (-1) := by
    refine le_trans ?_ (Real.exp_neg_one_gt_d9.le.trans' (show (36 : ℝ) / 100 ≤ _ by norm_num))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg σ)]
  calc (2 * ⌈3*r/10⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈3*r/10⌉₊ ≤ Real.exp (-1) ^ ⌈3*r/10⌉₊ := by gcongr
    _ = Real.exp (-⌈3*r/10⌉₊) := by rw [← Real.exp_nat_mul, mul_neg_one]
    _ ≤ Real.exp (-(3*r/10)) := Real.exp_le_exp.2 (neg_le_neg (Nat.le_ceil (3*r/10)))


variable [v080436] {s : Sc} (h : Window s)
include h

theorem tiny (n : ℕ) : 0 < s.w109547 n := pow_pos (inv_pos.mpr h.positive) _

theorem shrink {n m : ℕ} (hne : m ≤ n) : s.w109547 n ≤ s.w109547 m := by
  rw [Sc.w109547, Sc.w109547, inv_pow, inv_pow]
  exact inv_anti₀ (pow_pos h.positive _) (pow_le_pow_right₀ (by linarith [h.scale]) hne)

theorem step {c : ℝ} (hh : c ≤ s.lam) (n : ℕ) :
    c * s.w109547 (n+1) ≤ s.w109547 n := by
  refine le_trans (mul_le_mul_of_nonneg_right hh (h.tiny _).le) ?_
  rw [Sc.w109547, Sc.w109547, pow_succ', ←mul_assoc, mul_inv_cancel₀ h.positive.ne', one_mul]

theorem tiny_one (n : ℕ) : s.w109547 n ≤ 1 := by
  simpa [Sc.w109547] using h.shrink (Nat.zero_le n)

theorem log_scale : 40 * Real.log s.lam ≤ v594492 s := by
  have ht := h.pos
  have root : 20000 ≤ √(v594492 s) :=
    Real.le_sqrt_of_sq_le (le_trans (by norm_num) h.size.huge)
  have hs := Real.sq_sqrt ht.le
  have a := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 ht)
  rw [Real.log_sqrt ht.le] at a
  have b := Real.log_le_log h.positive h.upper
  rw [Real.log_pow] at b
  norm_num at b
  nlinarith

theorem clip_budget {r : ℝ} (ht : (10:ℝ)^6 ≤ r) (hlr : 40 * Real.log s.lam ≤ r) {L : Type} [w694147 L] (x : w560912 L) (a : ℝ≥0) (hx : w523772 x)
    (ha : (a:ℝ) ≤ s.lam ^ 3) (hσ : 13/10 * √(r) * w225675 x ≤ a) :
    dist x (x.v311397 a) ≤ s.w109547 3 := by
  have hl := h.positive
  have w109547 := h.tiny
  have hpow : s.lam ^ (4 * 3) ≤ Real.exp (3*r/10) := by
    apply (Real.log_le_iff_le_exp (pow_pos hl _)).1
    rw [Real.log_pow]
    norm_num
    linarith only [hlr, Real.log_nonneg (show 1 ≤ s.lam by linarith only [h.scale])]
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | pos
  · have root : 0 < 13/10 * √(r) := by positivity
    have zero : x = 0 := w196176.1 (le_antisymm              (nonpos_of_mul_nonpos_right hσ root) (w603083 x))
    have range : w032032 x (0 : ℝ≥0) := zero ▸ ⟨w560912.w747297 (by simp), fun _ => w560912.w185575⟩
    rw [range.w630759, dist_self]
    exact (w109547 3).le
  refine (pow_le_pow_iff_left₀ dist_nonneg (w109547 3).le two_ne_zero).1 ?_
  calc dist x (x.v311397 a) ^ 2 ≤ a ^ 2 * (2 * ⌈3*r/10⌉₊ * w225675 x ^ 2 / a ^ 2) ^ ⌈3*r/10⌉₊ :=
        hx.w386026 le_rfl pos (Nat.ceil_pos.2 (by linarith))
    _ ≤ (s.lam ^ 3) ^ 2 * Real.exp (-(3*r/10)) := by
        gcongr
        exact clip_tail ht pos (w603083 x) hσ
    _ ≤ (s.lam ^ 3) ^ 2 * (s.lam ^ (4 * 3))⁻¹ := by
      rw [Real.exp_neg]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hl _) hpow) (sq_nonneg _)
    _ = s.w109547 3 ^ 2 := by rw [Sc.w109547, inv_pow]; field

theorem clip {L : Type} [w694147 L] (x : w560912 L) (a : ℝ≥0) (hx : w523772 x)
    (ha : (a:ℝ) ≤ s.lam ^ 3) (hσ : 10 * √(v594492 s) * w225675 x ≤ a) :
    dist x (x.v311397 a) ≤ s.w109547 3 := by
  exact h.clip_budget h.big h.log_scale x a hx ha
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num : (13:ℝ)/10 ≤ 10) (Real.sqrt_nonneg _)) (w603083 _)).trans hσ)

variable {A : v746865} {d : v622112 A} (hA : d.w339979 2000)
include hA

/-- Clip at a specified range after establishing the subgaussian tail estimate.
The smoothing parameter r controls accuracy independently of the chosen width. -/
theorem rat_range {r W : ℝ} (ht : (10 : ℝ)^6 ≤ r) (hr : r ≤ v594492 s) (hlr : 40 * Real.log s.lam ≤ r)
    (x : w142571 v642603) (hx : x.v818032)
    (norm : w225675 (A.F x) ^ 2 ≤ r ^ 2)
    (hW : W ≤ r^2) (fall : 13/10 * √r * w225675 (A.F x) ≤ W - 1) :
    ∃ w, IsRat d w W s.lam ∧ dist w (A.F x) ≤ s.w109547 2 := by
  have hl := (pow_le_pow_left₀ (show 0 ≤ r by linarith) hr 2).trans (h.room (show 2 ≤ 40 by decide))
  have hC : 2 * 2000 * r ^ 1 ≤ s.lam :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hr 1) (by norm_num)).trans
      (h.absorb (by linarith only [ht,hr]) (by decide))
  have hl₁ : 1 ≤ s.lam := by linarith only [h.scale]
  have δ₀ := h.tiny (2+1)
  have δ₁ := h.step h.scale 2
  have δ₂ := h.tiny_one 2
  have hn : w225675 (A.F x) ≤ (r) := (pow_le_pow_iff_left₀ (w603083 _) (by linarith) two_ne_zero).1 norm
  have a0 : 0 ≤ W-1 := le_trans
    (mul_nonneg (by positivity : (0:ℝ) ≤ 13/10 * √r) (w603083 _)) fall
  let a : ℝ≥0 := ⟨W-1,a0⟩
  have ha : (a:ℝ) = W-1 := rfl
  have w278090 : 13/10 * √r * w225675 (A.F x) ≤ a := fall
  have tail := h.clip_budget (by linarith only [ht]) hlr (A.F x) a (w407632 hx) (by linarith [le_self_pow₀ hl₁ (show (3 : ℕ) ≠ 0 by decide)]) w278090
  obtain ⟨fin, height⟩ := hA.w780036 x _ 0 δ₀ a hx
  have w305471 : dist (((A.F x).v189190 _ 0 δ₀).v311397 a) (A.F x) ≤ s.w109547 2 := by
    have w994276 := (w560912.w743507 a).dist_le_mul (A.F x) ((A.F x).v189190 _ 0 δ₀)
    have round := w560912.w756577 (θ := 0) δ₀ (A.F x)
    rw [w280452 A, Real.sqrt_one, mul_one] at round
    rw [NNReal.coe_one, one_mul] at w994276
    rw [dist_comm] at tail
    linarith [dist_triangle_left (((A.F x).v189190 _ 0 δ₀).v311397 a) (A.F x) ((A.F x).v311397 a)]
  obtain ⟨w219048, mean⟩ := w473092 (w280452 A) (((A.F x).v189190 _ 0 δ₀).v311397 a) (A.tow058570.w292090 hx).1
  refine ⟨_, (IsRat.w219048 hA fin (w199992 a _)).mono (by linarith) (height.trans ?_), w219048.trans w305471⟩
  have := mul_le_mul_of_nonneg_left (show w225675 (A.F x) + s.w109547 (2 + 1) ≤ 2 * (r) by linarith) hA.nonneg
  rw [pow_one] at hC
  linarith

theorem rat_budget {r : ℝ} (ht : (10 : ℝ)^6 ≤ r) (hr : r ≤ v594492 s) (hlr : 40 * Real.log s.lam ≤ r)
    (x : w142571 v642603) (hx : x.v818032)
    (norm : w225675 (A.F x) ^ 2 ≤ r ^ 2) :
    ∃ w, IsRat d w (r ^ 2) s.lam ∧ dist w (A.F x) ≤ s.w109547 2 := by
  apply h.rat_range hA ht hr hlr x hx norm le_rfl
  have hn := (pow_le_pow_iff_left₀ (w603083 _) (by linarith : 0 ≤ r) two_ne_zero).1 norm
  have root : 11 ≤ √r := Real.le_sqrt_of_sq_le (by linarith)
  have sq : √r * √r = r := Real.mul_self_sqrt (by linarith)
  calc 13/10 * √r * w225675 (A.F x) ≤ 13/10 * √r * r := by gcongr
    _ ≤ (r-1) * r := by gcongr; nlinarith
    _ ≤ _ := by nlinarith

/-- The two entries of the seed have joint entropy at most 225r.
This gives width linear in r for the clipped frequency. -/
theorem seed_frequency {r : ℝ} (ht : (10:ℝ)^6 ≤ r) (hr : r ≤ v594492 s)
    (hlr : 40 * Real.log s.lam ≤ r) {Γ : Type} (Z : w131897 → Γ)
    (hZ : Loc Z) (hH : H Z ≤ 225*r) :
    ∃ w, IsRat d w (20*r) s.lam ∧ dist w (w851296 A.tow058570 Z) ≤ s.w109547 2 := by
  have hsize := (w761826 (W := A.tow058570) hZ).trans_le hH
  refine h.rat_range hA ht hr hlr _ (w437213 hZ) (hsize.trans (by nlinarith)) (by nlinarith) ?_
  have hp : 0 < r := by linarith
  refine le_trans (b := 39/2 * r) ?_ (by linarith)
  refine (pow_le_pow_iff_left₀ (mul_nonneg (by positivity) (w603083 _))
    (by positivity) two_ne_zero).1 ?_
  rw [mul_pow,mul_pow, Real.sq_sqrt hp.le]
  change (13/10 : ℝ) ^ 2 * r * w225675 (w851296 A.tow058570 Z) ^ 2 ≤ _
  linarith only [mul_le_mul_of_nonneg_left hsize hp.le]

theorem rat (x : w142571 v642603) (hx : x.v818032)
    (norm : w225675 (A.F x) ^ 2 ≤ v594492 s ^ 2) :
    ∃ w, IsRat d w (v594492 s ^ 2) s.lam ∧ dist w (A.F x) ≤ s.w109547 2 := by
  exact h.rat_budget hA h.big le_rfl h.log_scale x hx norm

theorem fixed_frequency {r : ℝ} (ht : (10 : ℝ)^6 ≤ r) (hr : r ≤ v594492 s) (hlr : 40 * Real.log s.lam ≤ r)
   {Γ : Type} (Z : w131897 → Γ) (hZ : Loc Z)
    (hH : H Z ≤ r ^ 2) :
    ∃ w, IsRat d w (r ^ 2) s.lam ∧ dist w (w851296 A.tow058570 Z) ≤ s.w109547 2 :=
  h.rat_budget hA ht hr hlr _ (w437213 hZ) ((w761826 hZ).trans_le hH)

theorem frequency {Γ : Type} (Z : w131897 → Γ) (hZ : Loc Z)
    (hH : H Z ≤ v594492 s ^ 2) :
    ∃ w, IsRat d w (v594492 s ^ 2) s.lam ∧ dist w (w851296 A.tow058570 Z) ≤ s.w109547 2 :=
  h.rat hA _ (w437213 hZ) ((w761826 hZ).trans_le hH)

theorem negative (I : Finset v642603) (hH : H (w886509 I) ≤ v594492 s ^ 2) :
    ∃ w, IsRat d w (v594492 s ^ 2) s.lam ∧ dist w (w457746 A.tow058570 I) ≤ s.w109547 2 :=
  h.rat hA _ (w497121 I) ((w222774 I).2.trans_le hH)

end Window
end ErdosWoods.Three.Residue
