import Three.Residue.IntervalScale
import Three.Residue.Reduction

/-!
# Transport of local integer random variables

The interval construction uses two independent uniform variables
and a shear. Specialize Project 11's M84917 to the cutoff at n = 2,
using only the width λ ≤ J.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators

open Filter Topology MeasureTheory
open private w357961.w080701.w358252 w357961.w080701.w957314 w357961.w080701.w366709
  w357961.w080701.w669270 w357961.w080701.w373917 from P.M84917
namespace Window
variable [v080436] {s : Sc} (h : Window s)
include h

theorem domain : s.J ^ 20 ≤ s.v929462 2 10 ∧
    ∀ p : w353565 10 s.J, (((p.1 : ℕ) ^ 2 : ℕ) : ℝ) * s.J ^ 20 ≤ s.v929462 2 10 := by
  have w513829 : 1 ≤ s.J := by linarith only [h.large]
  have h1 : 1 ≤ 2 * s.J ^ 10 := by linarith [one_le_pow₀ (n := 10) w513829]
  refine ⟨le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)) h.base.2.2, fun p => le_trans ?_ h.base.2.2⟩
  push_cast
  gcongr
  exact (pow_le_pow_left₀ (by positivity) p.2.2 2).trans (pow_le_pow_right₀ h1 (by omega))

theorem approximate (q : ℕ) [NeZero q] (X : w131897 → ZMod q)
    (c : ℤ) (hq : s.v929462 2 10 ≤ q) (hX : w369767 X) (p : w353565 10 s.J) :
    ∃ E : w131897 → ZMod ((p.1 : ℕ) ^ 2), w369767 E ∧
      v780494 (fun ω => E ω ≠ w398963 _ (fun ω => w136914 X ω - c) ω) ≤ s.J⁻¹ ^ 5 := by
  have hs := h.domain
  have w513829 := h.large
  have hq' : (s.v929462 2 10 : ℝ) ≤ q := by exact_mod_cast hq
  have w147580 : s.J ^ 15 ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  obtain ⟨hm, hτ⟩ := w357961.w080701.w358252 w513829 (Nat.cast_nonneg ((p.1 : ℕ) ^ 2)) (q := q)
    (le_trans (by gcongr) ((hs.2 p).trans hq')) (by exact_mod_cast NeZero.pos q)
  obtain ⟨E, hE, -, w745764⟩ := v724198.w242266 (Nat.cast_le.1 hm) hX (v724198.w873154 hX.1)
  refine ⟨fun ω => E ω - c, hE.comp (w546029 (Equiv.subRight (c : ZMod ((p.1 : ℕ) ^ 2)))),
    (v724198.w325027 w745764 fun ω e => by simp [w398963, w136914, e]).trans ?_⟩
  linarith [(by positivity : 0 ≤ (((p.1 : ℕ) ^ 2 : ℕ) : ℝ) / q)]

theorem on_grid (q : ℕ) [NeZero q] (X : w131897 → ZMod q)
    (hq : s.v929462 2 10 ≤ q) (hX : w369767 X) : w323743 s 2 10 (w136914 X) := by
  have w513829 := h.large
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := h.approximate q X 0 hq hX p
  simp only [sub_zero] at hτ
  exact ⟨E, hE, hτ.trans (le_mul_of_one_le_left (by positivity) one_le_two)⟩

theorem local_lift {V : w131897 → ℤ} (hV : w323743 s 2 10 V) (p : w353565 10 s.J) :
    ∃ E : w131897 → ZMod ((p.1 : ℕ) ^ 2), w648824 s E V := by
  have w513829 := h.large
  obtain ⟨E, hE, hτ⟩ := hV.2 p
  refine ⟨E, hE, hτ.trans ?_⟩
  calc 2 * s.J⁻¹ ^ 5 ≤ s.J * s.J⁻¹ ^ 5 := by gcongr
    _ = s.J⁻¹ ^ 4 := by field_simp

theorem law (z : ℝ) (L : w131897 → ℤ) (hz : s.w637976 2 10 ≤ z) (hL : v322820 s.J z L) :
    w323743 s 2 10 L := by
  have hD : 20 ≤ s.w637976 2 10 := h.base.1
  have w333658 : 0 ≤ z := by linarith [hD]
  refine ⟨hL.v807956, fun p => ?_⟩
  have hq : s.v929462 2 10 ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
    have : s.v929462 2 10 ≤ ⌊Real.exp z⌋₊ :=
      Nat.le_floor ((Real.le_exp_log _).trans (Real.exp_le_exp.2 hz))
    omega
  obtain ⟨E, hE, hτ⟩ := h.approximate _ _ ⌊Real.exp z⌋₊ hq (v724198.w333730 (w357961.w080701.w366709 w333658) 0) p
  obtain ⟨I, hI, hI'⟩ := v724198.w181075 (w357961.w080701.w373917 z 0) hL.v807956
  obtain ⟨g, -, hg⟩ := w872715 hI hI' (ε := s.J⁻¹ ^ 5) fun A => by
    rw [w357961.w080701.w669270 w333658]
    exact (abs_sub_le_iff.1 ((w357961.w080701.w957314.1 hL).2 A)).2
  replace hτ := (w428642 g (v724198.w863886 hE.1 (w357961.w080701.w373917 z 0) fun e v => e ≠ (v : ZMod _))).trans_le hτ
  refine ⟨w205776 g E, hE.w205776 g, le_trans (v724198.w268309 fun ω h₁ h₂ => ?_) ((add_le_add hτ hg).trans_eq (by ring))⟩
  rw [w398963, ← not_not.1 h₂]
  exact h₁

theorem incidence (z : ℝ) (l l' : ℕ) (hz : 30 * s.w637976 2 10 ≤ z)
    (ne : w876262 (z / 2 + s.w637976 2 10) l ≠ w876262 (z - Real.log (w288375 z)) l') :
    let X := v339805 (z / 2 + s.w637976 2 10) l
    let Y := v339805 (z - Real.log (w288375 z)) l'
    let L := fun ω => X ω + w288375 z * Y ω
    v322820 s.J z L ∧
    (∀ v : ℤ, |(v : ℝ)| ≤ s.lam → ∃ g : w328301,
      v780494 (fun ω => w205776 g (v908891 X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) ∧
    ∀ p : w353565 10 s.J, ∃ E : w131897 → ZMod ((p.1 : ℕ) ^ 2), w369767 E ∧ Indep E L ∧
      v780494 (fun ω => E ω ≠ w398963 _ Y ω) ≤ s.J⁻¹ ^ 5 := by
  intro X Y L
  have hs := h.domain
  have w513829 := h.large
  set D : ℝ := (s.v929462 2 10 : ℝ)
  have w147580 : ∀ a : ℝ, a ≤ s.J ^ 5 → a * s.J ^ 15 ≤ D := fun a ha =>
    le_trans (by rw [show 20 = 5 + 15 from rfl, pow_add]; gcongr) hs.1
  have w697661 : s.J ≤ s.J ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
  have hD : 2 ≤ D := (w513829.trans (le_self_pow₀ (by linarith) (by norm_num))).trans hs.1
  have hD0 : 0 < D := by linarith
  have w121947 : Real.exp (s.w637976 2 10) = D := Real.exp_log hD0
  have hΔ : 0 ≤ s.w637976 2 10 := Real.log_nonneg (by linarith)
  have hx : D ^ 2 ≤ Real.exp (z / 2) := by
    rw [← w121947, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hQ : 0 < w288375 z := Nat.floor_pos.2 (Real.one_le_exp (by linarith))
  have w337609 : Real.exp z = Real.exp (z / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨⟨hA, hB, hM₁, hM₂⟩, hk, e₁, e₂, e₃, e₄⟩ := v724198.w883345 hD hx (A := ⌊Real.exp (z / 2 + s.w637976 2 10)⌋₊)
    (B := ⌊Real.exp (z - Real.log (w288375 z))⌋₊) (Q := w288375 z) (M := ⌊Real.exp z⌋₊) (by rw [Real.exp_add, w121947]) rfl
    (by rw [Real.exp_sub, Real.exp_log (by exact_mod_cast hQ), w337609]) (by rw [w337609]) rfl
  have : NeZero (w288375 z) := ⟨hQ.ne'⟩
  have : NeZero ((2 * ⌊Real.exp (z / 2 + s.w637976 2 10)⌋₊ + 1) / w288375 z) := ⟨fun e => by
    rw [e, Nat.cast_zero] at hk
    linarith⟩
  have hXY := w250976.2 ⟨v724198.w333730 (l := l) (by omega), v724198.w333730 (l := l') (by omega),
    v724198.w545128 ne⟩
  have small := (w357961.w080701.w358252 w513829 zero_le_one (w147580 1 (by linarith)) hD0).2
  have w727708 : 6 / D = 6 * (1 / D) := by ring
  have h0 : 0 ≤ 1 / D := by positivity
  refine ⟨w357961.w080701.w957314.2 ⟨v724198.w863886 (w357961.w080701.w373917 _ l) (w357961.w080701.w373917 _ l') fun a b => a + w288375 z * b, fun A =>
    (v724198.w798835 rfl hXY hM₁ hM₂ A).trans (by linarith)⟩, fun v w573381 => ?_, fun p => ?_⟩
  · obtain ⟨g, hg⟩ := v724198.w636818 hXY v
    refine ⟨g, hg.trans ?_⟩
    have hv' := (w357961.w080701.w358252 w513829 (abs_nonneg (v : ℝ)) (w147580 _ (by linarith [h.lJ])) hD0).2
    calc _ ≤ |(v : ℝ)| * (2 / D) := by rw [mul_div_assoc]; gcongr
      _ = 2 * (|(v : ℝ)| / D) := by ring
      _ ≤ _ := by linarith [(by positivity : 0 ≤ |(v : ℝ)| / D)]
  ·
    have hm : (((p.1 : ℕ) ^ 2 : ℕ) : ℝ) * 4 * s.J ^ 15 ≤ D := by
      refine le_trans ?_ (hs.2 p)
      rw [mul_assoc, show 20 = 5 + 15 from rfl, pow_add]
      gcongr
      exact le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two w513829 5)
    obtain ⟨hm₁, hm₂⟩ := w357961.w080701.w358252 w513829 (Nat.cast_nonneg ((p.1 : ℕ) ^ 2)) (le_trans (by linarith) hk) (by linarith)
    obtain ⟨E, hE, hi, hτ⟩ := v724198.w176550 rfl (Nat.cast_le.1 hm₁) hXY
    have w632629 : 0 ≤ s.J⁻¹ ^ 5 := by positivity
    exact ⟨E, hE, hi, hτ.trans (by linarith)⟩

end Window
end ErdosWoods.Three.Residue
