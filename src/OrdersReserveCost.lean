import OrdersLevelRoom

/-! # Absorption of all residue losses into the initial row count -/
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



theorem sqrt_loss (hg : (12:ℝ) ≤ G) (h : (a:ℝ) ≤ cap G) :
    Batch.loss (pitch G) a ≤ (G:ℝ)^413 := by
  have hg' : (1:ℝ) ≤ G := by linarith
  have hg₀ : (0:ℝ) < G := by linarith
  unfold Batch.loss pitch
  have hs : Real.sqrt a ≤ (G:ℝ)^412 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,h.trans_eq (by unfold cap;rw [←pow_mul])⟩
  have he : 10*((1:ℝ)/G^1600)*a ≤ 1 := by
    rw [←mul_div_assoc,mul_one,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans (absorb hg' (by decide)
      (by linarith))
  apply le_trans (add_le_add he hs)
  rw [show (G:ℝ)^413 = G*(G:ℝ)^412 from pow_succ' _ 412]
  linarith only [one_le_pow₀ (n:=412) hg',
    mul_le_mul_of_nonneg_right hg (show (0:ℝ) ≤ G^412 by positivity)]

theorem allowance_le (hg : (12:ℝ) ≤ G)
    (hn : (a:ℝ) ≤ cap G) (he : (7:ℝ)^m ≤ G)
    {ω q : ℝ} (hω : 0 ≤ ω) (hq : log q ≤ G) :
    Batch.allowance m (pitch G) (span G) ω q a ≤ ω*(G:ℝ)^665 := by
  have h₀ : 0 ≤ Batch.loss (pitch G) a := by unfold Batch.loss pitch;positivity
  have hs := sqrt_loss hg hn
  unfold Batch.allowance span
  calc
    _ ≤ 7^m * (G:ℝ)^250 * ω * G * Batch.loss (pitch G) a := by gcongr
    _ ≤ (G:ℝ) * (G:ℝ)^250 * ω * G * (G:ℝ)^413 := by gcongr
    _ = _ := by ring

theorem loss_small {V : Type} [Fintype V] (U : Deck V m)
    (hg : (12:ℝ) ≤ G) (hN : ∀ i, (U.n i:ℝ) ≤ cap G)
    (he : (7:ℝ)^m ≤ G) (hq : ∀ i, log (Nat.card (U.F i)) ≤ G)
    (hc : (Fintype.card V:ℝ) ≤ G) (hb : (G:ℝ)^720 ≤ b)
    (I : Sector) : 4*Deck.Wires.waste U (pitch G) I (span G) ≤ I.mass*b/4 := by
  have hp := I.mass_pos
  have hs := sum_le_sum (s:=Finset.univ) fun i _ =>
    allowance_le hg (hN i) he hp.le (hq i)
  rw [sum_const,card_univ,nsmul_eq_mul] at hs
  rw [le_div_iff₀ (by norm_num)]
  unfold Deck.Wires.waste
  calc
    _ ≤ 4 * ((Fintype.card V:ℝ) * (I.mass * G^665)) * 4 := by gcongr
    _ ≤ G * (G * (I.mass * G^665)) * G := by gcongr <;> linarith
    _ = I.mass * G^668 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((power_le (by linarith : (1:ℝ) ≤ G) (by decide : 668 ≤ 720)).trans hb) hp.le

#print axioms loss_small
end ErdosWoods.Comparison.Orders.Tree.Tuning
