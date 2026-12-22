import OrdersPowerLimits

/-! # Uniform calibration for the active radii -/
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


variable {a : ℝ}

omit [IsGalois ℚ K] in
private theorem gauge {W Y : ℝ}
    (h₁ : (12:ℝ) ≤ G) (ha : 1 ≤ a)
    (hl : PowerLimits K s k G ε ξ a)
    (j : s.Leaf) (hw : G^99 - (G:ℝ)^2 ≤ W ∧ W ≤ (G:ℝ)^104)
    (hy : -1 ≤ Y ∧ Y ≤ (G:ℝ)^3) :
    let r := s.share j * W + Y + sphereTerm K + ξ
    a ≤ r ∧ slack G * r ≤ a⁻¹ := by
  dsimp only
  have hG : (1:ℝ) ≤ G := by linarith
  have hg : (0:ℝ) < G := zero_lt_one.trans_le hG
  have hs : 0 < s.share j := by unfold Shape.share;positivity
  have hu : s.share j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨hn,hp⟩ := abs_le.mp hl.fixed
  constructor
  · have hw' : 4*(G:ℝ)^2 ≤ W := by
      linarith only [hw.1,sq_nonneg (G:ℝ),power_le hG (by decide : 3 ≤ 99),
        mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (G:ℝ)^2)]
    linarith only [hn,hy.1,hG,hl.height,mul_le_mul_of_nonneg_left hw' hs.le,
      mul_le_mul_of_nonneg_left (hl.share j) hg.le]
  · have hw' : s.share j * W ≤ (G:ℝ)^104 :=
      (mul_le_mul_of_nonneg_left hw.2 hs.le).trans (mul_le_of_le_one_left (by positivity) hu)
    have hq : (G:ℝ) ≤ G^104 := le_self_pow₀ hG (by decide)
    have hr : s.share j * W + Y + sphereTerm K + ξ ≤ (G:ℝ)^105 := by
      linarith only [hw', hp, hy.2, hq,power_le hG (by decide : 3 ≤ 104),
        mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (G:ℝ)^104)]

    refine (mul_le_mul_of_nonneg_left hr (show 0 ≤ slack G by unfold slack;positivity)).trans ?_
    unfold slack
    have hx := zero_lt_one.trans_le ha
    field_simp
    exact hl.height.trans (le_self_pow₀ hG (by decide))

include hπ hs hj b in
omit [Fintype R] in
theorem active_radius (hl : PowerLimits K s k G ε ξ a) (ha : 1 ≤ a)
    (i : slices p α × R) (j : s.Leaf) :
    let y := Active.radius (J i.2 j) j (freeWidth p penalty (S.base G) i.1)
        (C.elapsed p P.V S.β i.1 j) ξ
    a ≤ y ∧ slack G * y ≤ a⁻¹ := by
  apply gauge P.strong ha hl j (P.freeWidth_bounds p hπ i.1)
  have hd : 0 ≤ tolerance G := by unfold tolerance; positivity
  have hh := C.signal_width p b P.V S.β r J ρ hs hj hd i j
  have hp : 1 ≤ factor (P.V.path S.β (C.itinerary p b r i)) j := factor_pos _ _
  have hx := log_nonneg (Nat.one_le_cast.mpr hp : (1:ℝ) ≤ _)
  exact ⟨by linarith only [hh.2,hx,hl.extra], hh.1.trans
    ((P.V.path_ceiling S.β _ hd j).trans (P.runs _ (appended_legal ..)))⟩

#print axioms active_radius
end Program
end ErdosWoods.Comparison.Orders.Tree.Tuning
