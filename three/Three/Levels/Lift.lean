import Three.Levels.Context

/-!
# Rounding a single frequency

Adapted from P.M15264 and P.M36416 in Project 11. The lift uses
one scaled rounding. No errors from a sum of rounded terms enter.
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
open w439130.E.w790156.Single
open w439130.E.w790156.w178017

theorem lift : CanLift := by
  classical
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

  have t0 : 0 < W.t := by linarith
  have t1 : 1 ≤ W.t := by linarith
  have size := w080701.w355114 w632629 w333658 0
  obtain ⟨ht, mem, _, 𝒥, hζ, get⟩ := W.w647818
  obtain ⟨hη, hη'⟩ := w684300 ht
  let l : W.Λ := ⟨7071/10000 * W.t^(W.b+1),by simp [Lift.Λ,band]⟩
  have unique (a : W.Λ) : a = l := by
    apply Subtype.ext
    exact Finset.mem_singleton.mp a.property
  have hl := mem l l.2
  let u := w080701.lo (v066965 W.t) l
  have u0 : 0 ≤ u := mul_nonneg hl.1.le (by linarith)
  have up : u ≤ W.t ^ (W.b + 1) :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) hl.1.le) hl.2
  have coe : (u.toNNReal : ℝ) = u := Real.coe_toNNReal _ u0
  obtain ⟨y₀,w757149,h⟩ := get l j z _ hC hz' size
  obtain ⟨y,fin,rank,cost,near⟩ := w665973 d h.1 h.range u.toNNReal
  rw [coe] at rank cost
  have w501155 : w904492.w327685 y W.w690414 := by
    refine rank.v558824 (Nat.le_floor ?_)
    push_cast
    have he := Nat.ceil_lt_add_one (show 0 ≤ u * (W.t+2) by positivity)
    have hx : W.t + 4 ≤ W.t^4 := by
      nlinarith [pow_le_pow_right₀ t1 (by norm_num : 2 ≤ 4)]
    have hb := one_le_pow₀ t1 (n:=W.b+1)
    have e : W.t ^ (W.b+5) = W.t ^ (W.b+1) * W.t^4 := by ring
    rw [e]
    nlinarith only [he,mul_le_mul_of_nonneg_right up (show 0 ≤ W.t+2 by positivity),
      mul_le_mul_of_nonneg_left hx (show 0 ≤ W.t^(W.b+1) by positivity),hb]
  have hB1 : (((w403962.w515762 W.J).filter fun P : Nat.Primes => P.1 ∈ w757149).card : ℝ) ≤ w757149.card := by
    have hsub : ((w403962.w515762 W.J).filter fun P : Nat.Primes => P.1 ∈ w757149).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        w757149 := by
      intro x hx
      obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 hx
      exact (Finset.mem_filter.1 hP).2
    exact_mod_cast (Finset.card_map _).symm.trans_le (Finset.card_le_card hsub)

  refine ⟨y, (w403962.w515762 W.J).filter fun P => P.1 ∈ w757149, fin, w501155, ?_, ?_, ?_⟩
  · have val : w927159 W.t W.Λ = u ^ 2 * w080701.v489123 (v066965 W.t) := by
      simp only [w927159,Lift.Λ,band,Finset.sum_singleton]
      rfl
    rw [val]
    have hlog : 0 ≤ Real.log W.J :=
      Real.log_nonneg ((by norm_num : (1:ℝ) ≤ 20).trans W.scales.w310904)
    unfold Lift.w513643 Lift.w676101
    refine cost.trans ((mul_le_mul_of_nonneg_left h.2.2.2.2.1 u0).trans ?_)
    change u * ((1 + 4 / W.t) * ((j : ℕ) + 1) * u * _ * z + _) ≤ _
    have eu : 22 * u ≤ 16 * W.t^(W.b+1) := by
      have le : u ≤ (l:ℝ) := mul_le_of_le_one_right hl.1.le (by linarith)
      change u ≤ 7071/10000 * W.t^(W.b+1) at le
      linarith only [le,pow_pos t0 (W.b+1)]
    linarith only [mul_le_mul_of_nonneg_right eu (show 0 ≤ W.t^W.C * (10^30 * (2 * Real.log W.J + 4)^5) by positivity)]
  · refine hB1.trans (h.2.2.2.2.2.1.trans ?_)
    have e : 10 * W.t⁻¹ ^ 4 ≤ W.t⁻¹ ^ 3 := by
      rw [pow_succ,←mul_assoc]
      have b : W.t⁻¹ ≤ 1 / 20 := by rw [one_div]; exact inv_anti₀ (by norm_num) w739633
      linarith only [mul_le_mul_of_nonneg_left b (show 0 ≤ W.t⁻¹ ^ 3 by positivity),
        show 0 ≤ W.t⁻¹ ^ 3 by positivity]
    have card0 : (0:ℝ) ≤ w473136 W.J := by positivity
    exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ W.t⁻¹^3 by positivity]) card0) (by positivity)
  · intro P hP w982678
    have hnot : P.1 ∉ w757149 := fun a => w982678 (Finset.mem_filter.2 ⟨hP,a⟩)
    have w903072 := Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_subtype.1 hP)).1
    have h1 : W.J ^ 10 ≤ ((P : ℕ) : ℝ) := Nat.ceil_le.1 w903072.1
    have h2 : ((P : ℕ) : ℝ) ≤ 2 * W.J ^ 10 := (Nat.le_floor_iff (by positivity)).1 w903072.2
    have : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    obtain ⟨E, w904687, w655835⟩ := w651118 z ((P : ℕ) ^ n)
    have w441161 := (w655835 w333658).trans (w902308 hB.w310904 hB.w115411 (by linarith only [hB.w959163.2.1]) hz h2)
    refine ⟨E, by unfold w403962.w239044; exact ⟨w904687, w441161⟩, ?_⟩

    have round := ((v746865.w586893 P).dist_le_mul _ _).trans ((one_mul _).trans_le near)
    have red := h.reduceAt size.v807956 h1 h2 hnot w904687 w441161
    have single : (Finset.univ : Finset W.Λ) = {l} := by
      ext a
      simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]
      exact unique a
    rw [(hζ P h1 h2).2, w158275, w042595]
    erw [single,Finset.sum_singleton,
      (𝒥 P h1 h2).w872667 E _ _ w904687]
    rw [v746865.w817772] at round
    refine (dist_triangle _ _ _).trans (add_le_add round ?_)
    rw [w903466.v039638]
    have u' : u ≤ 7071 / 10000 * W.t^(W.b+1) := by
      have a : u ≤ (l:ℝ) := mul_le_of_le_one_right hl.1.le (by linarith)
      refine a.trans ?_
      change 7071/10000 * W.t^(W.b+1) ≤ _
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    refine le_trans (mul_le_mul (coe.le.trans u') red dist_nonneg (by positivity)) ?_
    exact le_of_eq (by ring)

#print axioms lift
end ErdosWoods.Three.Levels
