import Three.Residue.ShortGrid
import P.M46390
import P.M40305

/-!
# Dual estimates on the shorter grid

Adapted from Project 11, P.M46390 and P.M40305, under the Apache License 2.0.
-/

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w969710
open w357961 w357961.w080701 w903466
open w357961.w080701.v645675 (v272779 w501155)
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open w439130.E.w999802 (w875686)

open private w788263 w072395 w965837 w494622 w562668 w376631 w843284 w996567 from P.M46390

theorem shortDual : ShortDual := by
  intro p _ _ V n t η l ν q w654594 hν w002935
  unfold w593731 at w002935
  have t0 : 0 < t := by linarith [w654594.w641148]
  have t1 : 1 ≤ t := by linarith [w654594.w641148]
  have hl : l ≤ ⌈l⌉₊ := Nat.le_ceil l
  have w794563 : (⌈l⌉₊ : ℝ) < l + 1 := Nat.ceil_lt_add_one (by linarith [w654594.par.w079641])
  have w105799 : t ^ 5 + 3 ≤ l := by
    have a : t ≤ t ^ 5 := le_self_pow₀ t1 (by norm_num)
    have b : t ≤ t ^ 15 := le_self_pow₀ t1 (by norm_num)
    have : t ^ 5 * t ≤ t ^ 5 * t ^ 15 := mul_le_mul_of_nonneg_left b (by positivity)
    nlinarith [w654594.pow, pow_add t 5 15, w654594.w641148]
  have hh : (shortCount t : ℝ) < t ^ 5 / 256 + 1 := Nat.ceil_lt_add_one (by positivity)
  generalize hk : ⌈l⌉₊ = k at w002935 hl w794563
  generalize hH : shortCount t = h at hh ⊢
  have hp : h + 1 + k < p := by
    have : (h : ℝ) + 1 + k < p := by linarith [w654594.par.lp,pow_pos t0 5]
    exact_mod_cast this
  have w303567 : 3 ≤ k := by
    have : (3 : ℝ) ≤ k := by linarith [pow_pos t0 5]
    exact_mod_cast this
  obtain ⟨hc', hc, hd⟩ := w996567 (AlgebraicClosure (ZMod p)) hp
  have w450000 : (0 : ℝ) < k := by positivity
  set c' : Fin k → ℤ := fun i => ((i : ℕ) : ℤ) + 1
  set z : Fin k → V.M.F := fun i => q (c' i)
  set g : ℤ → V.M.F := w512847 p c' z
  have hz : ∑ i, w225675 (z i) = k * ν := by simp [z, fun σ => (w002935 σ).1]
  have w783511 : ∀ σ, w225675 (g σ) = w225675 (g 0) := fun σ => by
    simp only [g, w965837]
    exact w862496 p _ _ _ _
  refine ⟨fun σ => (k : ℝ≥0)⁻¹ • g σ, (k : ℝ)⁻¹ * w225675 (g 0), fun σ => ?_⟩
  obtain ⟨hq, -, hg⟩ := w002935 σ
  obtain ⟨low, w305471⟩ := hg (g σ) rfl
  have w254702 : w225675 ((k : ℝ≥0)⁻¹ • g σ) = (k : ℝ)⁻¹ * w225675 (g σ) := by rw [w889675]; simp
  have hdist : dist ((k : ℝ≥0)⁻¹ • g σ) (q σ) ≤ 3 / t := by
    have e : q σ = (k : ℝ≥0)⁻¹ • ((k : ℝ≥0) • q σ) := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [e, w903466.v039638]
    calc ((k : ℝ≥0)⁻¹ : ℝ) * dist (g σ) ((k : ℝ≥0) • q σ) ≤ (k : ℝ)⁻¹ * (3 * l / t) := by
          push_cast; gcongr
      _ = 3 / t * (l / k) := by ring
      _ ≤ 3 / t := mul_le_of_le_one_right (by positivity) ((div_le_one w450000).2 hl)
  refine ⟨by rw [w254702, w783511], hdist, fun a ha => ?_⟩
  set G := w225675 (g σ) with hG
  have w400965 : 0 ≤ G := w603083 _
  rw [← w783511 σ, ← hG]
  have key : k * ν - G ≤ w469999 η l / (ν - 1) := by
    have w214124 : 0 ≤ k * ν - G := by linarith [(w100240 p hc' z σ).trans_eq hz]
    have w040689 : ν - (k : ℝ)⁻¹ * G ≤ 3 / t := by
      have := v645675.w324380 (q σ) ((k : ℝ≥0)⁻¹ • g σ)
      rw [hq, w254702, dist_comm] at this
      exact (le_abs_self _).trans (this.trans hdist)
    have w823203 : 3 / t ≤ 2 := by rw [div_le_iff₀ t0]; linarith [w654594.w641148]
    have w654377 : k * (ν - 2) ≤ G := by
      have : k * (ν - (k : ℝ)⁻¹ * G) ≤ k * 2 := mul_le_mul_of_nonneg_left (by linarith) w450000.le
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ w450000.ne', one_mul] at this
      linarith
    rw [le_div_iff₀ (by linarith)]
    have : 2 * k * ((k * ν - G) * (ν - 1)) ≤ 2 * k * w469999 η l := by
      nlinarith [mul_le_mul_of_nonneg_left (show 2 * k * (ν - 1) ≤ k * ν + G by linarith) w214124]
    exact le_of_mul_le_mul_left this (by positivity)
  have w821279 : Disjoint (w788263 (AlgebraicClosure (ZMod p)) (v272779 (h + 2))) (w788263 _ c') := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [w788263, Finset.mem_image, Finset.mem_univ, true_and] at hx hx'
    obtain ⟨v, rfl⟩ := hx
    obtain ⟨i, e⟩ := hx'
    exact hd i v (OnePoint.coe_injective e)
  have test := w075803.w229568 p V.mass _ _ w821279 (by rw [w843284 hc']; exact w303567) (w072395 (v272779 (h + 2)) a)
    (fun _ => 0) (w072395 c' z)
    (fun v => ⟨w494622 ha v, w560912.w745794, w494622 (fun i => (w002935 _).2.1) v⟩) (k : ℝ≥0)
    (by rw [w843284 hc']; simp) ((σ : AlgebraicClosure (ZMod p)) : OnePoint _)
  have hz' : ∑ v ∈ w788263 _ c', w225675 (w072395 c' z v) = k * ν := by
    rw [w376631 hc', ← hz]
    exact Finset.sum_congr rfl fun i _ => congrArg w225675 (w562668 hc' z i)
  simp only [w360789, w087532, Finset.sum_const_zero, add_zero, w376631 hc, w562668 hc, hz',
    ← w965837] at test
  change ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (v272779 (h + 2) v)) * G) - G * (k * ν - G) ≤
    w530770 (w512847 p (v272779 (h + 2)) a σ) (g σ) at test
  change _ ≤ w530770 (w512847 p (v272779 (h + 2)) a σ) ((k : ℝ≥0)⁻¹ • g σ)
  rw [w659468]
  have e : ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (v272779 (h + 2) v)) * G) =
      G * ∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (v272779 (h + 2) v))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
  rw [e] at test
  have main : G * (∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (v272779 (h + 2) v))) - w469999 η l / (ν - 1))
      ≤ w530770 (w512847 p (v272779 (h + 2)) a σ) (g σ) := by
    nlinarith [mul_le_mul_of_nonneg_left key w400965]
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left main (by positivity)

open w252970 in
theorem shortEstimate : ShortDual → w753329 → ShortEstimate := by
  intro hT hH p _ _ V n t η l ν r e r₀ q y a σ hR hν hq he w573381
  obtain ⟨γ, μ, hγ⟩ := hT hR (by linarith) hq
  have w217079 : (0 : ℝ) < t := by linarith [hR.w641148]
  have w482674 : 3 / t ≤ 1 := by rw [div_le_one w217079]; linarith [hR.w641148]
  have w568896 : 0 ≤ 3 / t := by positivity
  have hμ : ν - 3 / t ≤ μ := by
    have h := w572884 (q σ) (γ σ)
    rw [(hq σ).1, (hγ σ).1, dist_comm] at h
    linarith [(hγ σ).2.1]
  have w714569 : 0 < μ := by linarith
  have hS : ∑ v, (μ - dist (a v) (γ (v272779 _ v))) - w469999 η l / (ν - 1) ≤
      w225675 (w512847 p (v272779 _) a σ) := by
    have h := ((hγ σ).2.2 a fun v => (w573381 v).2.2.1).trans (w415601 _ _)
    rw [(hγ σ).1, mul_comm (w225675 _)] at h
    exact le_of_mul_le_mul_left h w714569
  have w925635 : ∀ v, w225675 (a v) - μ + dist (a v) (γ (v272779 _ v)) ≤
      if (v : ℕ) < 2 then 2 * e + 2 * r₀ else e ^ 2 / ν + 2 * r₀ := by
    intro v
    obtain ⟨hy, w415551, -, ha⟩ := w573381 v
    obtain ⟨w104049, w104840, -⟩ := hγ (v272779 _ v)
    have w516914 := (hq (v272779 _ v)).1
    have w187941 : dist (y v) (γ (v272779 _ v)) ≤ e - 1 + 3 / t := by
      linarith [dist_triangle (y v) (q (v272779 _ v)) (γ (v272779 _ v)), dist_comm (q (v272779 _ v)) (γ (v272779 _ v))]
    have hay := w572884 (a v) (v467792 v • y v)
    have w626393 := dist_triangle (a v) (v467792 v • y v) (γ (v272779 _ v))
    unfold v467792 at hay w626393 ha
    split_ifs at hay w626393 ha ⊢ with w291978
    · rw [one_smul] at hay w626393 ha
      have hr := w572884 (y v) (q (v272779 _ v))
      rw [hy, w516914] at hr
      rw [hy] at hay
      linarith
    · have w117673 := hH (γ (v272779 _ v)) (y v) e ν (by linarith) (by linarith) (by rw [w104049]; linarith)
      rw [w903466.w889675, hy] at hay
      rw [hy] at w117673
      push_cast at hay w117673
      linarith
  have hsum : ∑ v : Fin (shortCount t + 2), (w225675 (a v) - μ + dist (a v) (γ (v272779 _ v))) ≤
      2 * (2 * e + 2 * r₀) + shortCount t * (e ^ 2 / ν + 2 * r₀) := by
    refine (Finset.sum_le_sum fun v _ => w925635 v).trans (le_of_eq ?_)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hsplit : ∑ v, w225675 (a v) - ∑ v, (μ - dist (a v) (γ (v272779 _ v))) =
      ∑ v, (w225675 (a v) - μ + dist (a v) (γ (v272779 _ v))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have w351366 : shortLoss t η l ν e (2 * r₀) =
      w469999 η l / (ν - 1) + (2 * (2 * e + 2 * r₀) + shortCount t * (e ^ 2 / ν + 2 * r₀)) := by
    unfold shortLoss
    ring
  rw [w351366]
  linarith


end w439130.E.w969710
