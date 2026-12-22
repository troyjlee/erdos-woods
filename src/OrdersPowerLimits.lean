import OrdersPowerProgram

/-! # The large-log and aperture conditions hold uniformly in the selected position -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tuning
open NumberField Module IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open scoped Classical BigOperators
open Real Filter Finset Circuit WindowPrice ProbeCalculus Cone Tiling
open ErdosWoods.Comparison.Four.Spectral (Size)
open Residue Palette Instructions Radicals Schedule Discount

variable {G l : ℕ} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {D m k : ℕ}
   {s : Shape} {B ε : ℝ} {w₀ : Size} {F₀ : Discount.Layout w₀}
   {A : Pattern K s k F₀.Piece} {S : Setup K D s m B ε}
   {α : Type} [Fintype α] [DecidableEq α]
   {symbol : α → Fin (k+1)} {penalty : α → ℝ} {H : ℝ}
   {R : Type} [Fintype R]

namespace Program
variable (P : Program S F₀.mesh A G l)
    (p : Fin G) (b : Fin (G^2))
    (C : Config P.V symbol penalty H (depth G) G (G^2))
    (r : R → α) (J : R → s.Leaf → Board K F₀ → ℕ)
    (ρ : Gal(K/ℚ)) {ξ : ℝ}
    (hπ : ∀ x, penalty x = 0 ∨ penalty x = whole m D l)
    (hs : Shows J ρ r A symbol)
    (hj : ∀ i l w, J i l w ≤ 1)
    (he : ε + G * (k * tolerance G) ≤ ξ)


/-- These size conditions precede all mesh and choice of position parameters. -/
structure PowerLimits (K : Type) [Field K] [NumberField K] (s : Shape) (k G : ℕ)
    (ε ξ a : ℝ) : Prop where
  height : a ≤ G
  fixed : |sphereTerm K + ξ| ≤ G
  share : ∀ j : s.Leaf, 1 ≤ G * s.share j
  margin : ε + G * (k * tolerance G) ≤ ξ
  extra : G * (k * tolerance G) ≤ 1

omit [IsGalois ℚ K] in
theorem power_limits (K : Type) [Field K] [NumberField K] (s : Shape) (k : ℕ)
    {ε ξ : ℝ} (a : ℝ) (h : ε < ξ) :
    ∀ᶠ G : ℕ in atTop, PowerLimits K s k G ε ξ a := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have h₁ : ∀ᶠ G : ℕ in atTop, ∀ j : s.Leaf, 1 ≤ (G:ℝ) * s.share j := by
    exact eventually_all.mpr fun j =>
      (ht.atTop_mul_const (show 0 < s.share j by unfold Shape.share;positivity)).eventually
        (eventually_ge_atTop _)
  have hu : Tendsto (fun G : ℕ => (G:ℝ)*(k*tolerance G)) atTop (nhds 0) := by
    have hi := ((tendsto_pow_atTop (by decide : 999 ≠ 0)).comp ht).inv_tendsto_atTop
    have hq := hi.const_mul (k:ℝ)
    rw [mul_zero] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with G hG
    have hx : (0:ℝ) < G := by exact_mod_cast hG
    dsimp only [Pi.inv_apply,Function.comp_apply,tolerance]
    field_simp
  have hv := hu.const_add ε
  rw [add_zero] at hv
  filter_upwards [ht.eventually (eventually_ge_atTop a),
    ht.eventually (eventually_ge_atTop |sphereTerm K + ξ|),h₁,
    hv.eventually (gt_mem_nhds h),hu.eventually (gt_mem_nhds zero_lt_one)] with G ha hf hs hm he
  exact ⟨ha,hf,hs,hm.le,he.le⟩

omit [IsGalois ℚ K] [Fintype α] [DecidableEq α] in
include P hπ in
theorem freeWidth_bounds (i : slices p α) :
    (G:ℝ)^99-G^2 ≤ freeWidth p penalty (S.base G) i ∧
      freeWidth p penalty (S.base G) i ≤ (G:ℝ)^104 := by
  have hπ' (x : α) : 0 ≤ penalty x ∧ penalty x ≤ G := by
    rcases hπ x with h | h
    · rw [h];simp
    · rw [h];exact ⟨whole_nonneg S.low.gt,P.cut⟩
  refine ⟨sub_le_sub P.low ?_,(sub_le_self _ (sum_nonneg fun _ _ => (hπ' _).1)).trans P.high⟩
  calc
    _ ≤ ∑ _ : {j // j ≠ p}, (G:ℝ) := sum_le_sum fun j _ => (hπ' (i j)).2
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,sq]
      have h := Fintype.card_subtype_le (fun j : Fin G => j ≠ p)
      rw [Fintype.card_fin] at h
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)

#print axioms power_limits
#print axioms freeWidth_bounds
end Program
end ErdosWoods.Comparison.Orders.Tree.Tuning
