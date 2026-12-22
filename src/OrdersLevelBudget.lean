import OrdersLevelScales

/-! # Scale separation for the residue deck -/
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


theorem deck_room (hg : (3:ℝ) ≤ G) (hb : (b:ℝ) ≤ (G:ℝ)^721)
    (ha' : (a:ℝ) ≤ (G:ℝ)^100) (hm : (2:ℝ)^m ≤ G) (hl : ∀ i, (L.m i:ℝ) ≤ G)
    (i : Option L.ι) : ((R.deck (F.widths a ha) m).n i:ℝ) ≤ cap G := by
  have hg' : (1:ℝ) ≤ G := by linarith
  unfold cap Deck.n
  rw [Batch.size_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  cases i with
  | none =>
    have hd : (d:ℝ) ≤ (G:ℝ)^721 := le_trans (Nat.cast_le.mpr
      (by rw [F.length];apply Nat.le_mul_of_pos_left;positivity : d ≤ b)) hb
    calc
      (2:ℝ)^m * d ≤ G * (G:ℝ)^721 := by gcongr
      _ ≤ _ := absorb hg' (by decide) le_rfl
  | some i =>
    change (2:ℝ)^m * (↑(b*(a*L.m i)) : ℝ) ≤ _
    push_cast
    calc
      _ ≤ (G:ℝ) * ((G:ℝ)^721 * (G^100*(G:ℝ))) := by gcongr; exact_mod_cast hl i
      _ = (G:ℝ)^823 := by ring
      _ ≤ _ := power_le hg' (by decide)

theorem bias_bound (hg : (3:ℝ) ≤ G) (hm : (2:ℝ)^m ≤ G) :
    Deck.bias m (cap G) (span G) ≤ (G:ℝ)^1075 := by
  unfold Deck.bias cap span
  calc
    _ ≤ (G:ℝ) * (G:ℝ)^250 * G^824 := by gcongr
    _ = _ := by ring

theorem ceiling_bound (hg : (8:ℝ) ≤ G) (hm : (2:ℝ)^m ≤ G) :
    Deck.ceiling m (cap G) (span G) ≤ (G:ℝ)^1077 := by
  have h := bias_bound (by linarith : (3:ℝ) ≤ G) hm
  have h₀ : 0 ≤ Deck.bias m (cap G) (span G) := by
    unfold Deck.bias span cap; positivity
  unfold Deck.ceiling
  calc
    _ ≤ (G:ℝ) * (G * (G:ℝ)^1075) := by gcongr
    _ = _ := by ring

theorem lag_bound (hg : (8:ℝ) ≤ G) (hm : (2:ℝ)^m ≤ G) (hm' : (m:ℝ) ≤ G) :
    Deck.lag m (pitch G) (cap G) (span G) ≤ 1/(G:ℝ)^521 := by
  have h₁ := ceiling_bound hg hm
  have h₂ : (2:ℝ) ≤ G := by linarith
  unfold Deck.lag pitch
  calc
    _ ≤ (G:ℝ) * (G * (1/(G:ℝ)^1600) * (G:ℝ)^1077) := by
      have h₀ : 0 ≤ Deck.ceiling m (cap G) (span G) := by
        unfold Deck.ceiling Deck.bias span cap; positivity
      gcongr
    _ = _ := by
      have : (0:ℝ)<G := by linarith
      field_simp

#print axioms lag_bound
end ErdosWoods.Comparison.Orders.Tree.Tuning
