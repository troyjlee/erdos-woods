import OrdersAssemble

/-!
# Capacity of the simultaneous alphabets
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Residue
open NumberField Module IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open scoped Classical Matrix
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {a b d m n D : ℕ}
  {L : Low K D} {s : Tree.Shape}
variable {ι : Type} [Fintype ι] (β : Basis ι ℤ (𝓞 K))
open Real (exp log)

def Widths.Balanced (W : Widths) (m : ℕ) : Prop := W.b = 2*2^m*W.d

def Widths.width (W : Widths) (D : ℕ) (v : FinPlace K) (m : ℕ) :=
  start v + ((2^m*W.a:ℕ):ℝ) * log D

namespace Rig
variable (R : Rig L v) (W : Widths) (m : ℕ) (j : s.Leaf)

theorem share (hm : s.height ≤ m) : s.share j = rate m j / ((2^m:ℕ):ℝ) := by
  have hl := (s.depth_le j).trans hm
  rw [Tree.Shape.share,rate, Nat.cast_pow,Nat.cast_pow, Nat.cast_ofNat, one_div,inv_pow]
  conv_rhs => rhs; rw [←Nat.sub_add_cancel hl, pow_add]
  field_simp

theorem part_le (h : W.Balanced m) : count W m j ≤ W.b := by
  unfold count rate
  rw [h]
  exact Nat.mul_le_mul_right _
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le m _)).trans
      (Nat.le_mul_of_pos_left _ (by decide)))

theorem partial_width (hm : s.height ≤ m) :
    log ((D^(period W m j):ℕ):ℝ) + start v * rate m j / ((2^m:ℕ):ℝ) =
      s.share j * W.width D v m := by
  rw [Nat.cast_pow,Real.log_pow,share _ _ hm,Widths.width,period,Nat.cast_mul,Nat.cast_mul]
  field_simp
  ring

theorem capacity (I : Cone.Sector) (h : W.Balanced m) :
    Deck.Wires.capacity (R.deck W m) I = I.mass * W.b * finrank ℚ K * W.width D v m := by
  rw [Deck.Wires.capacity,Fintype.sum_option]
  simp only [deck, Deck.n, Batch.size_eq,Widths.span,site]
  have e : (∑ i, I.mass * ((2^m*(W.b*(W.a*L.m i)):ℕ):ℝ) * log (Nat.card (Res (L.v i)))) =
      I.mass * ((2^m*W.b*W.a:ℕ):ℝ) * (finrank ℚ K * log D) := by
    rw [← L.log_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [Low.k]
    push_cast
    ring
  rw [e,Widths.width,start,Nat.card_eq_fintype_card,h]
  have he : 0 < finrank ℚ K := Module.finrank_pos
  push_cast
  field_simp

#print axioms capacity
end Rig
end ErdosWoods.Comparison.Orders.Tree.Residue
