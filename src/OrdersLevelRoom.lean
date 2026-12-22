import OrdersLevelBudget

/-! # Realization of the deck budget and common terminal height -/
set_option maxRecDepth 13000
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tuning
open NumberField Module IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open scoped Classical BigOperators
open Real Filter Finset Circuit WindowPrice ProbeCalculus Cone Tiling
variable {G l : ℕ}

open Residue
variable {K : Type} [Field K] [NumberField K] {D a b d m k : ℕ}
  {v : FinPlace K} {L : Low K D} {s : Shape} (R : Rig L v)
  (F : Family v D b d s m) (ha : 0 < a)



theorem pitch_small (hg : (10:ℝ) ≤ G) : Pitch (pitch G) := by
  have hg₀ : (0:ℝ) < G := by linarith
  exact ⟨by unfold pitch;positivity,by
    unfold pitch;gcongr
    exact hg.trans ((pow_one _).ge.trans (power_le (by linarith) (by decide)))⟩

theorem time_lower (hg : (3:ℝ) ≤ G) (hs : (3:ℝ)^s.height ≤ G) :
    3^s.height*span G ≤ time G := by
  unfold span time
  calc
    _ ≤ (G:ℝ) * (G:ℝ)^250 := by gcongr
    _ = (G:ℝ)^251 := by ring
    _ ≤ _ := power_le (by linarith) (by decide)

theorem time_upper (hg : (1:ℝ) ≤ G) :
    time G ≤ upper m G + Deck.bias m (cap G) (span G) := by
  rw [upper,sub_add_cancel]
  exact power_le hg (by decide)

theorem ceiling_room (hg : (10:ℝ) ≤ G) (hm : (2:ℝ)^m ≤ G) :
    (G:ℝ)^1077 ≤ upper m G := by
  have hg' : (1:ℝ) ≤ G := by linarith
  unfold upper high
  rw [le_sub_iff_add_le]
  calc
    _ ≤ (G:ℝ)^1077 + G^1077 := add_le_add le_rfl
      ((bias_bound (by linarith : (3:ℝ) ≤ G) hm).trans (power_le hg' (by decide)))
    _ ≤ _ := by rw [←two_mul]; exact absorb hg' (by decide) (by linarith)

theorem deck_budget (hg : (10:ℝ) ≤ G) (hb : (b:ℝ) ≤ (G:ℝ)^721)
    (ha' : (a:ℝ) ≤ (G:ℝ)^100) (hm : (2:ℝ)^m ≤ G) (hl : ∀ i, (L.m i:ℝ) ≤ G)
    (hm' : (m:ℝ) ≤ G) (hm₃ : (3:ℝ)^m ≤ G) :
    (R.deck (F.widths a ha) m).Budget (pitch G) (cap G) (span G) (upper m G) := by
  have hg' : (1:ℝ) ≤ G := by linarith
  refine ⟨pitch_small hg, by unfold span;positivity,
    one_le_pow₀ hg',deck_room R F ha (by linarith) hb ha' hm hl,
    (lag_bound (by linarith) hm hm').trans ?_,
    (ceiling_bound (by linarith) hm).trans (ceiling_room hg hm),?_⟩
  · apply (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hg')).trans
    unfold span
    simpa using one_le_pow₀ (n:=250) hg'
  · refine le_trans ?_ (ceiling_room hg hm)
    unfold span
    calc
      _ ≤ (G:ℝ) * (G:ℝ)^250 := by gcongr
      _ = (G:ℝ)^251 := by ring
      _ ≤ _ := power_le hg' (by decide)

theorem lag_error (hg : (12:ℝ) ≤ G) (hm : (2:ℝ)^m ≤ G)
    (hm' : (m:ℝ) ≤ G) {W L : ℝ} (hW : W ≤ (G:ℝ)^104) (hW' : 0 ≤ W)
    (hL : L ≤ G) :
    L * (3 * Deck.lag m (pitch G) (cap G) (span G) * W) ≤ 1/4 := by
  have hg' : (1:ℝ) ≤ G := by linarith
  have hg₀ : (0:ℝ) < G := by linarith
  have h₁ := lag_bound (by linarith : (8:ℝ) ≤ G) hm hm'
  have h₂ : 0 ≤ Deck.lag m (pitch G) (cap G) (span G) := by
    unfold Deck.lag pitch Deck.ceiling Deck.bias cap span;positivity
  calc
    _ ≤ (G:ℝ) * (3 * (1/(G:ℝ)^521) * (G:ℝ)^104) := by gcongr
    _ = 3/(G:ℝ)^416 := by field_simp
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [power_le hg' (by decide : 1 ≤ 416)]

#print axioms deck_budget
end ErdosWoods.Comparison.Orders.Tree.Tuning
