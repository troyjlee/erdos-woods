import OrdersClockAllowance

/-! # Reserve costs as deleted integer layers -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tuning
open NumberField Module IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open scoped Classical BigOperators
open Real Filter Finset Circuit WindowPrice ProbeCalculus Cone Tiling
variable {G l : ℕ}

open Residue Residue.Family
variable {K : Type} [Field K] [NumberField K] {D m : ℕ}
    {v : FinPlace K} {α : Type} {penalty : α → ℝ}

def whole (m D x : ℕ) := ((2^m:ℕ):ℝ) * x * log D
def width₀ (v : FinPlace K) (m D G : ℕ) := start v + whole m D (G^100)
def withheld (l : ℕ) (p : ℝ) : ℕ := if p = 0 then 0 else l
def size (l : ℕ) (penalty : α → ℝ) (i : Fin G → α) :=
  G^100 - ∑ a, withheld l (penalty (i a))

theorem withheld_le (l : ℕ) (p : ℝ) : withheld l p ≤ l := by
  unfold withheld; split <;> omega

theorem size_le (i : Fin G → α) : size l penalty i ≤ G^100 := Nat.sub_le _ _

theorem abbreviated (hg : 2 ≤ G) (hl : l ≤ G) (i : Fin G → α) :
    G^98 + ∑ a, withheld l (penalty (i a)) ≤ G^100 := by
  have h : ∑ a, withheld l (penalty (i a)) ≤ G^2 := by
    refine (sum_le_sum fun j _ => (withheld_le _ _).trans hl).trans_eq ?_
    simp [sq]
  calc
    _ ≤ G^98 + G^98 := Nat.add_le_add_left (h.trans
      (Nat.pow_le_pow_right (by omega) (by decide))) _
    _ = 2*G^98 := (two_mul _).symm
    _ ≤ G*G^98 := Nat.mul_le_mul_right _ hg
    _ ≤ _ := by rw [←pow_succ'];exact Nat.pow_le_pow_right (by omega) (by decide)

theorem size_large (hg : 2 ≤ G) (hl : l ≤ G) (i : Fin G → α) :
    G^98 ≤ size l penalty i := Nat.le_sub_of_add_le (abbreviated hg hl i)

theorem size_positive (hg : 2 ≤ G) (hl : l ≤ G) (i : Fin G → α) :
    0 < size l penalty i := lt_of_lt_of_le (pow_pos (by omega) _) (size_large hg hl i)

theorem size_dvd (hg : 2 ≤ G) (hl : l ≤ G) (i : Fin G → α)
    {b : ℕ} (hb : b ∣ D^(G^98)) : b ∣ D^(2^m*size l penalty i) :=
  hb.trans (pow_dvd_pow _ ((size_large hg hl i).trans (Nat.le_mul_of_pos_left _ (by positivity))))

theorem layer_width (v : FinPlace K) (hg : 2 ≤ G) (hl : l ≤ G)
    (hp : ∀ a, penalty a = 0 ∨ penalty a = whole m D l) (i : Fin G → α) :
    width (v:=v) (m:=m) (D:=D) (size l penalty i) =
      Palette.Instructions.width penalty (width₀ v m D G) i := by
  have he (a) : whole m D (withheld l (penalty (i a))) = penalty (i a) := by
    unfold withheld
    split
    · next h => simp [whole,h]
    · next h => exact ((hp (i a)).resolve_left h).symm
  have hf : ∑ a, penalty (i a) =
      whole m D (∑ a, withheld l (penalty (i a))) := by
    refine (sum_congr rfl fun a _ => (he a).symm).trans ?_
    simp only [whole,Nat.cast_sum,Finset.sum_mul,Finset.mul_sum]
  rw [width,Palette.Instructions.width,width₀,hf,size,Nat.cast_mul,
    Nat.cast_sub (Nat.le_of_add_left_le (abbreviated hg hl i))]
  unfold whole
  ring

theorem blank_eq (p : Fin G) {i j : Fin G → α}
    (hi : penalty (i p) = 0) (hj : penalty (j p) = 0) (h : ∀ a, a ≠ p → i a = j a) :
    size l penalty i = size l penalty j :=
  congrArg (_ - ·) (sum_congr rfl fun a _ => congrArg (withheld l)
    (if he : a = p then by rw [he,hi,hj] else by rw [h a he]))

#print axioms layer_width
end ErdosWoods.Comparison.Orders.Tree.Tuning
